module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Jorge Cortes, "Set-valued
   regression and cautious suboptimization: From noisy data to optimality", arXiv:2506.07622,
   https://arxiv.org/abs/2506.07622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
public import Papers.arxiv_2506_07622.OnlineOptimization

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Probability.ConditionalProbability

/-!
# Ellipsoidal Noise Normalization, Overlap Bounds, Mean Width, and SVD Contraction

This module develops the geometric, measure-theoretic, and convex-analytic foundations for
uniformly distributed bounded-noise disturbances in Section IV of Jaap Eising and Jorge Cortés,
*Set-valued regression and cautious suboptimization: From noisy data to optimality*
(`arXiv:2506.07622v1`), under standard Lean axioms:

1. **Strict quadratic interior `openQuadSet`**: open ellipsoidal interior
   `{v | 0 < [1; v]ᵀ M [1; v]}`, Schur-complement and `lseParam` characterizations, openness,
   convexity, and strict-interior preservation under convex combinations with `quadSet`.
2. **Spectral ellipsoid-to-unit-ball normalization and uniform laws**: spectral square-root
   normalization `ellipsoidNormEquiv` and affine map `ellipsoidToUnitBall` sending `quadSet P` to
   the closed unit ball and `openQuadSet P` to the open unit ball, null boundary measure
   `volume (quadSet P \ openQuadSet P) = 0`, transport of `volume[|quadSet P]` to
   `TauCeti.Probability.uniformBallMeasure 0 1`, and consequences for random vectors satisfying
   `MeasureTheory.pdf.IsUniform`.
3. **Translated-ellipsoid overlap ratio `quadSetOverlapRatio`**: directional overlap supremum over
   the unit sphere, strict contraction `quadSetOverlapRatio P lam < 1` for `0 < lam`, and the
   single-step consistency probability bound under persistent excitation.
4. **Support function `supportFun`, `meanWidth`, deterministic parameter radius bounds, and the
   one-step SVD contraction**: Lipschitz continuity, integrability, monotonicity, and orthogonal
   invariance of `meanWidth`, deterministic diameter bounds `paramRadiusBound` for
   `consistentParams`, and uniform positive-probability mean-width contraction
   `exists_good_event_meanWidth_drop` via rectangular singular-value decomposition.

## Main declarations

- `Papers.arxiv_2506_07622.openQuadSet`, `Papers.arxiv_2506_07622.mem_openQuadSet_iff_lseParam`,
  `Papers.arxiv_2506_07622.isOpen_openQuadSet`, `Papers.arxiv_2506_07622.convex_openQuadSet`,
  `Papers.arxiv_2506_07622.combo_mem_openQuadSet`.
- `Papers.arxiv_2506_07622.ellipsoidMinScale`, `Papers.arxiv_2506_07622.ellipsoidNormEquiv`,
  `Papers.arxiv_2506_07622.ellipsoidToUnitBall`,
  `Papers.arxiv_2506_07622.openQuadSet_ae_eq_quadSet`,
  `Papers.arxiv_2506_07622.map_ellipsoidToUnitBall_cond_quadSet`,
  `Papers.arxiv_2506_07622.schurComp_pos_of_isUniform_quadSet`,
  `Papers.arxiv_2506_07622.ae_mem_openQuadSet_of_isUniform`.
- `Papers.arxiv_2506_07622.quadSetOverlapRatio`,
  `Papers.arxiv_2506_07622.quadSetOverlapRatio_lt_one`,
  `Papers.arxiv_2506_07622.prob_mem_consistentParams_le_quadSetOverlapRatio`.
- `Papers.arxiv_2506_07622.supportFun`, `Papers.arxiv_2506_07622.meanWidth`,
  `Papers.arxiv_2506_07622.meanWidth_image_linearIsometryEquiv`,
  `Papers.arxiv_2506_07622.shiftedParamSet`, `Papers.arxiv_2506_07622.paramRadiusBound`,
  `Papers.arxiv_2506_07622.norm_sub_le_paramRadiusBound`,
  `Papers.arxiv_2506_07622.exists_good_event_meanWidth_drop`.

## Source correspondence

In `main.tex` (`arXiv:2506.07622v1`):
- Section IV, lines 1188–1219 (`W^\top \sim \mathrm{uniform}(\mathcal{Z}(\Pi))`): uniform noise
  model over `quadSet P`, ellipsoidal geometry of
  `openQuadSet` and `quadSet`, translated-ellipsoid overlap ratio `quadSetOverlapRatio`,
  single-step consistency probability bound, and one-step mean-width contraction for the online
  parameter intersection sets.

## Formalization Notes

None.
-/

public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Metric Module
open scoped Matrix MatrixOrder InnerProductSpace Topology ENNReal

namespace Papers.arxiv_2506_07622

/-! ### Open Quadratic Sets and Convex Combinations -/

section OpenQuadSet
variable {ℓ : ℕ}

/-- Strict quadratic set `\mathcal{Z}^\circ(M) = {v ∈ ℝ^ℓ | 0 < [1; v]ᵀ M [1; v]}`. -/
def openQuadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) : Set (Fin ℓ → ℝ) :=
  {v | 0 < (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v)}
/-- Definitional expansion of `openQuadSet`. -/
lemma openQuadSet_def (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    openQuadSet M = {v | 0 < (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ
      M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v)} := by rfl
/-- Membership characterization for `openQuadSet`. -/
@[simp, grind =] lemma mem_openQuadSet_iff {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    {v : Fin ℓ → ℝ} : v ∈ openQuadSet M ↔ 0 < (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) ⬝ᵥ
      M *ᵥ (Sum.elim (fun _ : Unit ↦ (1 : ℝ)) v) := by rfl

/-- Schur-complement ellipsoidal characterization of `openQuadSet M`. -/
theorem mem_openQuadSet_iff_schurComp {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) {v : Fin ℓ → ℝ} :
    v ∈ openQuadSet M ↔ (v - (-(block22 M)⁻¹ *ᵥ block21 M)) ⬝ᵥ (-block22 M) *ᵥ
      (v - (-(block22 M)⁻¹ *ᵥ block21 M)) < schurComp M := by
  rw [mem_openQuadSet_iff, quadForm_eq_schurComp_sub hSymm h22, sub_pos]
/-- Characterization of `openQuadSet M` centered at `lseParam M`. -/
theorem mem_openQuadSet_iff_lseParam {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) {v : Fin ℓ → ℝ} :
    v ∈ openQuadSet M ↔ (v - lseParam M) ⬝ᵥ (-block22 M) *ᵥ (v - lseParam M) < schurComp M := by
  rw [mem_openQuadSet_iff_schurComp hSymm h22, ← lseParam_def]
/-- Characterization of `quadSet M` centered at `lseParam M`. -/
theorem mem_quadSet_iff_lseParam {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) {v : Fin ℓ → ℝ} :
    v ∈ quadSet M ↔ (v - lseParam M) ⬝ᵥ (-block22 M) *ᵥ (v - lseParam M) ≤ schurComp M := by
  rw [mem_quadSet_iff_schurComp hSymm h22, ← lseParam_def]

/-- Every strict quadratic set `openQuadSet M` is open. -/
theorem isOpen_openQuadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    IsOpen (openQuadSet M) := by
  rw [openQuadSet_def]; simp_rw [quadForm_eq_blocks]
  refine isOpen_lt continuous_const ?_; simp only [dotProduct, Matrix.mulVec]; fun_prop
/-- Measurability of `openQuadSet M`. -/
theorem measurableSet_openQuadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    MeasurableSet (openQuadSet M) := (isOpen_openQuadSet M).measurableSet
/-- Measurability of `quadSet M`. -/
theorem measurableSet_quadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    MeasurableSet (quadSet M) := (isClosed_quadSet M).measurableSet
/-- Inclusion `openQuadSet M ⊆ quadSet M`. -/
theorem openQuadSet_subset_quadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    openQuadSet M ⊆ quadSet M :=
  fun _ hv ↦ mem_quadSet_iff.mpr (le_of_lt (mem_openQuadSet_iff.mp hv))
/-- Inclusion `openQuadSet M ⊆ interior (quadSet M)`. -/
theorem openQuadSet_subset_interior_quadSet (M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ) :
    openQuadSet M ⊆ interior (quadSet M) :=
  interior_maximal (openQuadSet_subset_quadSet M) (isOpen_openQuadSet M)
/-- When `M.IsSymm`, `(-block22 M).PosDef`, and `0 < schurComp M`, the center `lseParam M` belongs
to `openQuadSet M`. -/
theorem lseParam_mem_openQuadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) (hs : 0 < schurComp M) :
    lseParam M ∈ openQuadSet M := by
  rwa [mem_openQuadSet_iff, quadForm_lseParam hSymm h22]
/-- For symmetric `M` with `(-block22 M).PosDef`, `openQuadSet M` is nonempty if and only if
`0 < schurComp M`. -/
theorem openQuadSet_nonempty_iff_schurComp_pos {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) :
    (openQuadSet M).Nonempty ↔ 0 < schurComp M := by
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hs ↦ ⟨lseParam M, lseParam_mem_openQuadSet hSymm h22 hs⟩⟩
  rw [mem_openQuadSet_iff_lseParam hSymm h22] at hv
  have hnn : 0 ≤ (v - lseParam M) ⬝ᵥ (-block22 M) *ᵥ (v - lseParam M) := by
    simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg _
  exact hnn.trans_lt hv

/-- Strict-interior convex-combination rule: if `u ∈ openQuadSet M`, `v ∈ quadSet M`, `0 ≤ t`, and
`t < 1`, then `(1 - t) • u + t • v ∈ openQuadSet M`. -/
theorem combo_mem_openQuadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) {u v : Fin ℓ → ℝ}
    (hu : u ∈ openQuadSet M) (hv : v ∈ quadSet M) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) • u + t • v ∈ openQuadSet M := by
  set Q := -block22 M; set c := lseParam M
  have hQsymm : Q.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg, (block22_isSymm_of_isSymm hSymm).eq]
  rw [mem_openQuadSet_iff_lseParam hSymm h22] at hu ⊢
  rw [mem_quadSet_iff_lseParam hSymm h22] at hv
  set u' := u - c; set v' := v - c
  have hcomb : (1 - t) • u + t • v - c = (1 - t) • u' + t • v' := by
    ext i; simp only [u', v', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have huv : v' ⬝ᵥ Q *ᵥ u' = u' ⬝ᵥ Q *ᵥ v' := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm.eq]
  have hid : ((1 - t) • u' + t • v') ⬝ᵥ Q *ᵥ ((1 - t) • u' + t • v') =
      (1 - t) * (u' ⬝ᵥ Q *ᵥ u') + t * (v' ⬝ᵥ Q *ᵥ v') -
        (1 - t) * t * ((u' - v') ⬝ᵥ Q *ᵥ (u' - v')) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, add_dotProduct,
      sub_dotProduct, dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, huv]; ring
  have hdiff_nn : 0 ≤ (u' - v') ⬝ᵥ Q *ᵥ (u' - v') := by
    simpa only [star_trivial] using h22.posSemidef.dotProduct_mulVec_nonneg (u' - v')
  have ht_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hterm_nn := mul_nonneg (mul_nonneg ht_pos.le ht0) hdiff_nn
  have hlt1 := mul_lt_mul_of_pos_left hu ht_pos
  have hle2 := mul_le_mul_of_nonneg_left hv ht0
  rw [hcomb, hid]; linarith
/-- If `M` is symmetric and `(-block22 M).PosDef`, then `openQuadSet M` is convex. -/
theorem convex_openQuadSet {M : Matrix (Unit ⊕ Fin ℓ) (Unit ⊕ Fin ℓ) ℝ}
    (hSymm : M.IsSymm) (h22 : (-block22 M).PosDef) : Convex ℝ (openQuadSet M) := by
  intro u hu v hv a b _ hb hab
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  rcases lt_or_eq_of_le (show b ≤ 1 by linarith) with hblt | rfl
  · exact combo_mem_openQuadSet hSymm h22 hu (openQuadSet_subset_quadSet M hv) hb hblt
  · simpa using hv

end OpenQuadSet

/-! ### Ellipsoid-to-Unit-Ball Normalization and Uniform Measure on `quadSet P` -/

section EllipsoidNormalization
variable {T : ℕ}

/-- Minimum eigenvalue of `-block22 P` when `-block22 P` is Hermitian and `0 < T` (`0`
otherwise). -/
def minNegBlock22Eigenvalue (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) : ℝ :=
  if h : (-block22 P).IsHermitian ∧ 0 < T then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) h.1.eigenvalues
  else 0
/-- Definitional expansion of `minNegBlock22Eigenvalue`. -/
lemma minNegBlock22Eigenvalue_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    minNegBlock22Eigenvalue P =
      if h : (-block22 P).IsHermitian ∧ 0 < T then
        Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.2⟩⟩) h.1.eigenvalues
      else 0 := by rfl
/-- At `T = 0`, `minNegBlock22Eigenvalue P = 0`. -/
@[simp, grind =] lemma minNegBlock22Eigenvalue_zero
    (P : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℝ) : minNegBlock22Eigenvalue P = 0 := by
  simp [minNegBlock22Eigenvalue_def]
/-- Positivity of `minNegBlock22Eigenvalue P` when `0 < T` and `(-block22 P).PosDef`. -/
theorem minNegBlock22Eigenvalue_pos {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (h22 : (-block22 P).PosDef) (hT : 0 < T) : 0 < minNegBlock22Eigenvalue P := by
  rw [minNegBlock22Eigenvalue_def]; split_ifs with h
  · exact (Finset.lt_inf'_iff _).mpr fun i _ ↦ h22.eigenvalues_pos i
  · exact absurd ⟨h22.isHermitian, hT⟩ h
private lemma minNegBlock22Eigenvalue_le_eigenvalue {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hH : (-block22 P).IsHermitian) (i : Fin T) :
    minNegBlock22Eigenvalue P ≤ hH.eigenvalues i := by
  rw [minNegBlock22Eigenvalue_def]; split_ifs with h
  · exact Finset.inf'_le _ (Finset.mem_univ i)
  · exact absurd ⟨hH, Nat.zero_lt_of_lt i.isLt⟩ h
/-- Quadratic-form lower bound `minNegBlock22Eigenvalue P * (v ⬝ᵥ v) ≤ v ⬝ᵥ (-block22 P) *ᵥ v`
when `(-block22 P).IsHermitian`. -/
theorem minNegBlock22Eigenvalue_mul_dotProduct_le {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hH : (-block22 P).IsHermitian) (v : Fin T → ℝ) :
    minNegBlock22Eigenvalue P * (v ⬝ᵥ v) ≤ v ⬝ᵥ (-block22 P) *ᵥ v := by
  let U : Matrix (Fin T) (Fin T) ℝ := hH.eigenvectorUnitary
  have hspec : -block22 P = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hnorm : (Uᵀ *ᵥ v) ⬝ᵥ (Uᵀ *ᵥ v) = v ⬝ᵥ v := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hquad : v ⬝ᵥ (-block22 P) *ᵥ v = ∑ i : Fin T, hH.eigenvalues i * ((Uᵀ *ᵥ v) i) ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [← hnorm, hquad]; simp only [dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [← sq]
  exact mul_le_mul_of_nonneg_right (minNegBlock22Eigenvalue_le_eigenvalue hH i) (sq_nonneg _)

/-- Lower spectral scaling constant `\sqrt{\lambda_{\min}(-P_{22}) / (P \mid P_{22})}` of the
ellipsoid normalization map. -/
def ellipsoidMinScale (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) : ℝ :=
  Real.sqrt (minNegBlock22Eigenvalue P / schurComp P)
/-- Definitional expansion of `ellipsoidMinScale`. -/
lemma ellipsoidMinScale_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    ellipsoidMinScale P = Real.sqrt (minNegBlock22Eigenvalue P / schurComp P) := by rfl
/-- At `T = 0`, `ellipsoidMinScale P = 0`. -/
@[simp, grind =] lemma ellipsoidMinScale_zero (P : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℝ) :
    ellipsoidMinScale P = 0 := by simp [ellipsoidMinScale_def]
/-- Nonnegativity of `ellipsoidMinScale P`. -/
@[simp] theorem ellipsoidMinScale_nonneg (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    0 ≤ ellipsoidMinScale P := Real.sqrt_nonneg _
/-- Strict positivity of `ellipsoidMinScale P` when `IsNoiseMatrix P`, `0 < T`, and
`0 < schurComp P`. -/
theorem ellipsoidMinScale_pos {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hT : 0 < T) (hs : 0 < schurComp P) : 0 < ellipsoidMinScale P :=
  Real.sqrt_pos.mpr (div_pos (minNegBlock22Eigenvalue_pos hP.neg_block22_posDef hT) hs)

private def ellipsoidNormMatrix {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) : Matrix (Fin T) (Fin T) ℝ :=
  let hH := hP.neg_block22_posDef.isHermitian
  Matrix.diagonal (fun i ↦ Real.sqrt (hH.eigenvalues i / schurComp P)) *
    (hH.eigenvectorUnitary : Matrix (Fin T) (Fin T) ℝ)ᵀ
private def ellipsoidNormInvMatrix {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) : Matrix (Fin T) (Fin T) ℝ :=
  let hH := hP.neg_block22_posDef.isHermitian
  (hH.eigenvectorUnitary : Matrix (Fin T) (Fin T) ℝ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hH.eigenvalues i / schurComp P))⁻¹)
private lemma ellipsoidNormMatrix_mul_inv {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidNormMatrix hP * ellipsoidNormInvMatrix hP = 1 := by
  let hH := hP.neg_block22_posDef.isHermitian
  let U : Matrix (Fin T) (Fin T) ℝ := hH.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hd : ∀ i : Fin T, Real.sqrt (hH.eigenvalues i / schurComp P) ≠ 0 := fun i ↦
    (Real.sqrt_pos.mpr (div_pos (hP.neg_block22_posDef.eigenvalues_pos i) hs)).ne'
  dsimp only [ellipsoidNormMatrix, ellipsoidNormInvMatrix]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, hU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext i; exact mul_inv_cancel₀ (hd i)
private lemma ellipsoidNormInvMatrix_mul_self {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidNormInvMatrix hP * ellipsoidNormMatrix hP = 1 := by
  let hH := hP.neg_block22_posDef.isHermitian
  let U : Matrix (Fin T) (Fin T) ℝ := hH.eigenvectorUnitary
  have hU : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hd : ∀ i : Fin T, Real.sqrt (hH.eigenvalues i / schurComp P) ≠ 0 := fun i ↦
    (Real.sqrt_pos.mpr (div_pos (hP.neg_block22_posDef.eigenvalues_pos i) hs)).ne'
  dsimp only [ellipsoidNormMatrix, ellipsoidNormInvMatrix]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun i : Fin T ↦
      (Real.sqrt (hH.eigenvalues i / schurComp P))⁻¹ *
        Real.sqrt (hH.eigenvalues i / schurComp P)) = 1 := by
    convert Matrix.diagonal_one using 2; ext i; exact inv_mul_cancel₀ (hd i)
  rw [hdiag, Matrix.one_mul, hU]
private lemma transpose_ellipsoidNormMatrix_mul_self {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    (ellipsoidNormMatrix hP)ᵀ * ellipsoidNormMatrix hP = (schurComp P)⁻¹ • (-block22 P) := by
  let hH := hP.neg_block22_posDef.isHermitian
  let U : Matrix (Fin T) (Fin T) ℝ := hH.eigenvectorUnitary
  have hspec : -block22 P = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
      hH.spectral_theorem
  dsimp only [ellipsoidNormMatrix]
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hdiag : (Matrix.diagonal fun i : Fin T ↦
      Real.sqrt (hH.eigenvalues i / schurComp P) *
        Real.sqrt (hH.eigenvalues i / schurComp P)) =
      (schurComp P)⁻¹ • Matrix.diagonal hH.eigenvalues := by
    ext i j; by_cases hij : i = j
    · subst hij
      have hpos := div_nonneg (hP.neg_block22_posDef.eigenvalues_pos i).le hs.le
      rw [Matrix.diagonal_apply_eq, Real.mul_self_sqrt hpos, Matrix.smul_apply,
        Matrix.diagonal_apply_eq, smul_eq_mul, div_eq_inv_mul]
    · simp [Matrix.diagonal_apply_ne _ hij]
  rw [hdiag, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← hspec]

/-- Continuous linear equivalence `(Fin T → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin T)` normalizing the
quadratic form `(schurComp P)⁻¹ * (v ⬝ᵥ (-block22 P) *ᵥ v)` to the squared Euclidean norm. -/
def ellipsoidNormEquiv {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    (Fin T → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin T) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ WithLp.toLp 2 (ellipsoidNormMatrix hP *ᵥ v)
      map_add' := fun u v ↦ by simp [Matrix.mulVec_add]
      map_smul' := fun c v ↦ by simp [Matrix.mulVec_smul]
      invFun := fun y ↦ ellipsoidNormInvMatrix hP *ᵥ y.ofLp
      left_inv := fun v ↦ by simp [Matrix.mulVec_mulVec, ellipsoidNormInvMatrix_mul_self hP hs]
      right_inv := fun y ↦ by
        ext i
        have h := congrFun (by
          rw [Matrix.mulVec_mulVec, ellipsoidNormMatrix_mul_inv hP hs, Matrix.one_mulVec] :
          ellipsoidNormMatrix hP *ᵥ (ellipsoidNormInvMatrix hP *ᵥ y.ofLp) = y.ofLp) i
        simpa using h }
/-- Explicit expansion of `ellipsoidNormEquiv` on `v : Fin T → ℝ`. -/
lemma ellipsoidNormEquiv_def {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (v : Fin T → ℝ) :
    ellipsoidNormEquiv hP hs v = WithLp.toLp 2
      ((Matrix.diagonal (fun i ↦
          Real.sqrt (hP.neg_block22_posDef.isHermitian.eigenvalues i / schurComp P)) *
        (hP.neg_block22_posDef.isHermitian.eigenvectorUnitary : Matrix (Fin T) (Fin T) ℝ)ᵀ) *ᵥ
        v) := by rfl
/-- Squared Euclidean norm identity for `ellipsoidNormEquiv`. -/
@[simp, grind =] theorem norm_ellipsoidNormEquiv_sq {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (v : Fin T → ℝ) :
    ‖ellipsoidNormEquiv hP hs v‖ ^ 2 = (schurComp P)⁻¹ * (v ⬝ᵥ (-block22 P) *ᵥ v) := by
  have happ : ellipsoidNormEquiv hP hs v = WithLp.toLp 2 (ellipsoidNormMatrix hP *ᵥ v) := rfl
  rw [happ, PiLp.norm_sq_eq_of_L2]
  have hsum : (∑ i : Fin T, ‖(ellipsoidNormMatrix hP *ᵥ v) i‖ ^ 2) =
      (ellipsoidNormMatrix hP *ᵥ v) ⬝ᵥ (ellipsoidNormMatrix hP *ᵥ v) := by
    simp [dotProduct, Real.norm_eq_abs, sq]
  rw [hsum, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    transpose_ellipsoidNormMatrix_mul_self hP hs, Matrix.smul_mulVec, smul_dotProduct, smul_eq_mul,
    dotProduct_comm]
/-- Uniform lower norm bound
`ellipsoidMinScale P * ‖WithLp.toLp 2 v‖ ≤ ‖ellipsoidNormEquiv hP hs v‖` for all `v : Fin T → ℝ`. -/
theorem ellipsoidMinScale_mul_norm_le {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (v : Fin T → ℝ) :
    ellipsoidMinScale P * ‖WithLp.toLp 2 v‖ ≤ ‖ellipsoidNormEquiv hP hs v‖ := by
  have hsq : (ellipsoidMinScale P * ‖WithLp.toLp 2 v‖) ^ 2 ≤ ‖ellipsoidNormEquiv hP hs v‖ ^ 2 := by
    rw [mul_pow, norm_ellipsoidNormEquiv_sq hP hs v, ellipsoidMinScale_def]
    have hnorm2 : ‖WithLp.toLp 2 v‖ ^ 2 = v ⬝ᵥ v := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hnorm2]; rcases Nat.eq_zero_or_pos T with rfl | hT
    · simp [Subsingleton.elim v 0]
    · have hpos := div_nonneg (minNegBlock22Eigenvalue_pos hP.neg_block22_posDef hT).le hs.le
      rw [Real.sq_sqrt hpos, div_eq_inv_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (minNegBlock22Eigenvalue_mul_dotProduct_le hP.neg_block22_posDef.isHermitian v)
        (inv_nonneg.mpr hs.le)
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Affine normalization bijection `w ↦ ellipsoidNormEquiv hP hs (w - lseParam P)` mapping
`quadSet P` onto the closed Euclidean unit ball and `openQuadSet P` onto the open unit ball. -/
def ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (w : Fin T → ℝ) :
    EuclideanSpace ℝ (Fin T) := ellipsoidNormEquiv hP hs (w - lseParam P)
/-- Definitional expansion of `ellipsoidToUnitBall`. -/
lemma ellipsoidToUnitBall_def {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (w : Fin T → ℝ) :
    ellipsoidToUnitBall hP hs w = ellipsoidNormEquiv hP hs (w - lseParam P) := by rfl
/-- Evaluating `ellipsoidToUnitBall` at `lseParam P` gives `0`. -/
@[simp, grind =] theorem ellipsoidToUnitBall_lseParam {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidToUnitBall hP hs (lseParam P) = 0 := by simp [ellipsoidToUnitBall_def]
/-- Subtracting `v` shifts `ellipsoidToUnitBall` by `ellipsoidNormEquiv hP hs v`. -/
theorem ellipsoidToUnitBall_sub {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (w v : Fin T → ℝ) :
    ellipsoidToUnitBall hP hs (w - v) =
      ellipsoidToUnitBall hP hs w - ellipsoidNormEquiv hP hs v := by
  rw [ellipsoidToUnitBall_def, ellipsoidToUnitBall_def, ← map_sub]; congr 1; abel
/-- Continuity of `ellipsoidToUnitBall hP hs`. -/
theorem continuous_ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    Continuous (ellipsoidToUnitBall hP hs) :=
  (ellipsoidNormEquiv hP hs).continuous.comp (continuous_id.sub continuous_const)
/-- Measurability of `ellipsoidToUnitBall hP hs`. -/
theorem measurable_ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    Measurable (ellipsoidToUnitBall hP hs) :=
  (continuous_ellipsoidToUnitBall hP hs).measurable

/-- Membership in `quadSet P` is equivalent to `‖ellipsoidToUnitBall hP hs w‖ ≤ 1`. -/
theorem mem_quadSet_iff_norm_ellipsoidToUnitBall_le_one
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) {w : Fin T → ℝ} :
    w ∈ quadSet P ↔ ‖ellipsoidToUnitBall hP hs w‖ ≤ 1 := by
  rw [mem_quadSet_iff_lseParam hP.isSymm hP.neg_block22_posDef, ellipsoidToUnitBall_def]
  have hnn := norm_nonneg (ellipsoidNormEquiv hP hs (w - lseParam P))
  have hsq : ‖ellipsoidNormEquiv hP hs (w - lseParam P)‖ ≤ 1 ↔
      ‖ellipsoidNormEquiv hP hs (w - lseParam P)‖ ^ 2 ≤ 1 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, norm_ellipsoidNormEquiv_sq hP hs, inv_mul_le_iff₀ hs, mul_one]
/-- Membership in `openQuadSet P` is equivalent to `‖ellipsoidToUnitBall hP hs w‖ < 1`. -/
theorem mem_openQuadSet_iff_norm_ellipsoidToUnitBall_lt_one
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) {w : Fin T → ℝ} :
    w ∈ openQuadSet P ↔ ‖ellipsoidToUnitBall hP hs w‖ < 1 := by
  rw [mem_openQuadSet_iff_lseParam hP.isSymm hP.neg_block22_posDef, ellipsoidToUnitBall_def]
  have hnn := norm_nonneg (ellipsoidNormEquiv hP hs (w - lseParam P))
  have hsq : ‖ellipsoidNormEquiv hP hs (w - lseParam P)‖ < 1 ↔
      ‖ellipsoidNormEquiv hP hs (w - lseParam P)‖ ^ 2 < 1 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  rw [hsq, norm_ellipsoidNormEquiv_sq hP hs, inv_mul_lt_iff₀ hs, mul_one]
/-- Preimage of the closed unit ball under `ellipsoidToUnitBall hP hs` equals `quadSet P`. -/
theorem preimage_closedBall_ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidToUnitBall hP hs ⁻¹' closedBall 0 1 = quadSet P := by
  ext w; simp [mem_quadSet_iff_norm_ellipsoidToUnitBall_le_one hP hs]
/-- Preimage of the open unit ball under `ellipsoidToUnitBall hP hs` equals `openQuadSet P`. -/
theorem preimage_ball_ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidToUnitBall hP hs ⁻¹' ball 0 1 = openQuadSet P := by
  ext w; simp [mem_openQuadSet_iff_norm_ellipsoidToUnitBall_lt_one hP hs]
/-- Preimage of the unit sphere under `ellipsoidToUnitBall hP hs` equals
`quadSet P \ openQuadSet P`. -/
theorem preimage_sphere_ellipsoidToUnitBall {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ellipsoidToUnitBall hP hs ⁻¹' sphere 0 1 = quadSet P \ openQuadSet P := by
  ext w
  simp only [mem_preimage, mem_sphere_zero_iff_norm, Set.mem_sdiff,
    mem_quadSet_iff_norm_ellipsoidToUnitBall_le_one hP hs,
    mem_openQuadSet_iff_norm_ellipsoidToUnitBall_lt_one hP hs, not_lt]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

private lemma exists_volume_preimage_ellipsoidToUnitBall
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ ∀ A : Set (EuclideanSpace ℝ (Fin T)),
      MeasurableSet A → volume (ellipsoidToUnitBall hP hs ⁻¹' A) = c * volume A := by
  let eOfLp : EuclideanSpace ℝ (Fin T) ≃L[ℝ] (Fin T → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin T → ℝ)).toContinuousLinearEquiv
  let L : EuclideanSpace ℝ (Fin T) ≃L[ℝ] EuclideanSpace ℝ (Fin T) :=
    eOfLp.trans (ellipsoidNormEquiv hP hs)
  set c : ℝ≥0∞ := ENNReal.ofReal |LinearMap.det (L.symm : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] _)|
  have hdet_ne : LinearMap.det (L.symm : EuclideanSpace ℝ (Fin T) →ₗ[ℝ] _) ≠ 0 :=
    (LinearEquiv.isUnit_det' L.symm.toLinearEquiv).ne_zero
  refine ⟨c, (ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)).ne', ENNReal.ofReal_ne_top,
    fun A hA ↦ ?_⟩
  have hdecomp : ellipsoidToUnitBall hP hs ⁻¹' A =
      (fun w : Fin T → ℝ ↦ w + (-lseParam P)) ⁻¹'
        ((@WithLp.toLp 2 (Fin T → ℝ)) ⁻¹' (L ⁻¹' A)) := by
    ext w; change ellipsoidNormEquiv hP hs (w - lseParam P) ∈ A ↔
      ellipsoidNormEquiv hP hs (w + -lseParam P) ∈ A
    rw [sub_eq_add_neg]
  have hLA : MeasurableSet (L ⁻¹' A) := hA.preimage L.continuous.measurable
  rw [hdecomp, measure_preimage_add_right,
    (PiLp.volume_preserving_toLp (Fin T)).measure_preimage hLA.nullMeasurableSet,
    Measure.addHaar_preimage_continuousLinearEquiv volume L A]

/-- When `0 < T`, `IsNoiseMatrix P`, and `0 < schurComp P`, the boundary
`quadSet P \ openQuadSet P` has Lebesgue measure zero. -/
theorem volume_quadSet_diff_openQuadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    volume (quadSet P \ openQuadSet P) = 0 := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨c, _, _, hvol⟩ := exists_volume_preimage_ellipsoidToUnitBall hP hs
  rw [← preimage_sphere_ellipsoidToUnitBall hP hs, hvol _ isClosed_sphere.measurableSet,
    Measure.addHaar_sphere volume (0 : EuclideanSpace ℝ (Fin T)) 1, mul_zero]
/-- Almost-everywhere equality `openQuadSet P =ᵐ[volume] quadSet P` under `0 < T`,
`IsNoiseMatrix P`, and `0 < schurComp P`. -/
theorem openQuadSet_ae_eq_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    openQuadSet P =ᵐ[volume] quadSet P := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (Set.sdiff_subset_iff.mpr ?_) (measure_empty (μ := volume)),
    volume_quadSet_diff_openQuadSet hT hP hs⟩
  simpa using openQuadSet_subset_quadSet P
/-- Strictly positive Lebesgue volume of `quadSet P` when `0 < T`, `IsNoiseMatrix P`, and
`0 < schurComp P`. -/
theorem volume_quadSet_pos {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    0 < volume (quadSet P) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  obtain ⟨c, hc0, _, hvol⟩ := exists_volume_preimage_ellipsoidToUnitBall hP hs
  rw [← preimage_closedBall_ellipsoidToUnitBall hP hs, hvol _ measurableSet_closedBall,
    Measure.addHaar_closedBall_eq_addHaar_ball]
  exact ENNReal.mul_pos hc0 (measure_ball_pos volume _ zero_lt_one).ne'
/-- Finite Lebesgue volume of `quadSet P` under `IsNoiseMatrix P`. -/
theorem volume_quadSet_lt_top {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) : volume (quadSet P) < ⊤ :=
  hP.isCompact_quadSet.measure_lt_top
/-- When `0 < T`, `IsNoiseMatrix P`, and `0 < schurComp P`, `volume[|quadSet P]` is a probability
measure. -/
theorem isProbabilityMeasure_cond_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    IsProbabilityMeasure (volume[|quadSet P]) :=
  cond_isProbabilityMeasure_of_finite (volume_quadSet_pos hT hP hs).ne'
    (volume_quadSet_lt_top hP).ne
/-- Pushing `volume[|quadSet P]` forward by `ellipsoidToUnitBall hP hs` yields
`TauCeti.Probability.uniformBallMeasure 0 1`. -/
theorem map_ellipsoidToUnitBall_cond_quadSet {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) :
    (volume[|quadSet P]).map (ellipsoidToUnitBall hP hs) =
      TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin T)) 1 := by
  obtain ⟨c, hc0, hctop, hvol⟩ := exists_volume_preimage_ellipsoidToUnitBall hP hs
  rw [← cond_congr_ae (openQuadSet_ae_eq_quadSet hT hP hs),
    ← preimage_ball_ellipsoidToUnitBall hP hs,
    TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero]
  exact ProbabilityTheory.map_cond_preimage (measurable_ellipsoidToUnitBall hP hs)
    hc0 hctop hvol measurableSet_ball

/-- If `X` is uniformly distributed on `quadSet P` under a probability measure `μ`, then
`volume (quadSet P) ≠ 0`. -/
theorem volume_quadSet_ne_zero_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume) :
    volume (quadSet P) ≠ 0 := by
  intro h0
  have h1 : (volume[|quadSet P]) Set.univ = 1 := by
    rw [← hu.map_eq, Measure.map_apply_of_aemeasurable hu.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [cond_eq_zero.mpr (Or.inr h0), FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1
/-- If `X` is uniformly distributed on `quadSet P` under a probability measure `μ`, then
`volume (quadSet P) ≠ ⊤`. -/
theorem volume_quadSet_ne_top_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume) :
    volume (quadSet P) ≠ ⊤ := by
  intro htop
  have h1 : (volume[|quadSet P]) Set.univ = 1 := by
    rw [← hu.map_eq, Measure.map_apply_of_aemeasurable hu.aemeasurable MeasurableSet.univ,
      preimage_univ, measure_univ]
  rw [cond_eq_zero.mpr (Or.inl htop), FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1
/-- Any random vector `X` satisfying `MeasureTheory.pdf.IsUniform X (quadSet P) μ volume` lies in
`quadSet P` almost everywhere. -/
theorem ae_mem_quadSet_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume) :
    ∀ᵐ ω ∂μ, X ω ∈ quadSet P := by
  rw [ae_iff]; change μ (X ⁻¹' (quadSet P)ᶜ) = 0
  rw [hu.measure_preimage (measurableSet_quadSet P).compl, inter_compl_self, measure_empty,
    ENNReal.zero_div]
/-- When `0 < T` and `IsNoiseMatrix P`, existence of a uniform random vector `X` on `quadSet P`
under a probability measure `μ` forces `0 < schurComp P`. -/
theorem schurComp_pos_of_isUniform_quadSet {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P)
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume) :
    0 < schurComp P := by
  rcases hP.schurComp_nonneg.eq_or_lt with hs0 | hs
  · exfalso
    have hsing := quadSet_eq_singleton_lseParam_of_schurComp_eq_zero
      hP.isSymm hP.neg_block22_posDef hs0.symm
    have hne := volume_quadSet_ne_zero_of_isUniform hu
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have : Nontrivial (Fin T → ℝ) := Function.nontrivial
    rw [hsing, measure_singleton] at hne; exact hne rfl
  · exact hs
/-- When `0 < T` and `IsNoiseMatrix P`, any random vector `X` uniformly distributed on `quadSet P`
under a probability measure `μ` lies in `openQuadSet P` almost surely. -/
theorem ae_mem_openQuadSet_of_isUniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P)
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume) :
    ∀ᵐ ω ∂μ, X ω ∈ openQuadSet P := by
  have hs : 0 < schurComp P := schurComp_pos_of_isUniform_quadSet hT hP hu
  rw [ae_iff]; change μ (X ⁻¹' (openQuadSet P)ᶜ) = 0
  rw [hu.measure_preimage (measurableSet_openQuadSet P).compl, ← Set.sdiff_eq,
    volume_quadSet_diff_openQuadSet hT hP hs, ENNReal.zero_div]

end EllipsoidNormalization

/-! ### Translated-Ellipsoid Overlap Ratio and Single-Step Consistency Probability -/

section OverlapRatio
variable {k T : ℕ}

/-- Directional worst-case relative overlap `\eta(\lambda)` of `quadSet P` with its translate by
`\lambda u` over unit directions `u ∈ S^{T-1}`. -/
def quadSetOverlapRatio (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (lam : ℝ) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin T) ↦
    ((volume (((fun w ↦ lam • u.ofLp + w) '' quadSet P) ∩ quadSet P)) /
      volume (quadSet P)).toReal) '' sphere 0 1)
/-- Definitional expansion of `quadSetOverlapRatio`. -/
lemma quadSetOverlapRatio_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (lam : ℝ) :
    quadSetOverlapRatio P lam =
      sSup ((fun u : EuclideanSpace ℝ (Fin T) ↦
        ((volume (((fun w ↦ lam • u.ofLp + w) '' quadSet P) ∩ quadSet P)) /
          volume (quadSet P)).toReal) '' sphere 0 1) := by rfl
/-- At `T = 0`, the unit sphere is empty so `quadSetOverlapRatio P lam = 0`. -/
@[simp, grind =] lemma quadSetOverlapRatio_fin_zero
    (P : Matrix (Unit ⊕ Fin 0) (Unit ⊕ Fin 0) ℝ) (lam : ℝ) :
    quadSetOverlapRatio P lam = 0 := by
  have hemp : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 = ∅ := by
    ext u; simp [Subsingleton.elim u 0]
  simp [quadSetOverlapRatio_def, hemp]

private lemma overlap_toReal_le_one {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (A B : Set α) : (ν (A ∩ B) / ν B).toReal ≤ 1 := by
  by_cases h0 : ν B = 0
  · simp [measure_mono_null inter_subset_right h0]
  · by_cases htop : ν B = ⊤
    · simp [htop]
    · have hle : ν (A ∩ B) / ν B ≤ 1 :=
        (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans_eq
          (ENNReal.div_self h0 htop)
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
private lemma bddAbove_overlap_sphere (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (lam : ℝ) :
    BddAbove ((fun u : EuclideanSpace ℝ (Fin T) ↦
      ((volume (((fun w ↦ lam • u.ofLp + w) '' quadSet P) ∩ quadSet P)) /
        volume (quadSet P)).toReal) '' sphere 0 1) := by
  refine ⟨1, ?_⟩; rintro _ ⟨_, _, rfl⟩; exact overlap_toReal_le_one volume _ _

/-- Nonnegativity of `quadSetOverlapRatio P lam`. -/
theorem quadSetOverlapRatio_nonneg (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (lam : ℝ) :
    0 ≤ quadSetOverlapRatio P lam := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [quadSetOverlapRatio_def]
    let e₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ 1
    exact ENNReal.toReal_nonneg.trans
      (le_csSup (bddAbove_overlap_sphere P lam) ⟨e₀, by simp [e₀], rfl⟩)
/-- Upper bound `quadSetOverlapRatio P lam ≤ 1`. -/
theorem quadSetOverlapRatio_le_one (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (lam : ℝ) :
    quadSetOverlapRatio P lam ≤ 1 := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  · rw [quadSetOverlapRatio_def]
    let e₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ 1
    have hne : (sphere (0 : EuclideanSpace ℝ (Fin T)) 1).Nonempty := ⟨e₀, by simp [e₀]⟩
    refine csSup_le (hne.image _) ?_; rintro _ ⟨_, _, rfl⟩; exact overlap_toReal_le_one volume _ _

private lemma quadSet_overlap_eq_closedBall_overlap {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) (v : Fin T → ℝ) :
    volume (((fun w ↦ v + w) '' quadSet P) ∩ quadSet P) / volume (quadSet P) =
      volume ((((ellipsoidNormEquiv hP hs v) + ·) ''
          closedBall (0 : EuclideanSpace ℝ (Fin T)) 1) ∩
        closedBall 0 1) / volume (closedBall (0 : EuclideanSpace ℝ (Fin T)) 1) := by
  obtain ⟨c, hc0, hctop, hvol⟩ := exists_volume_preimage_ellipsoidToUnitBall hP hs
  set y := ellipsoidNormEquiv hP hs v
  set B := closedBall (0 : EuclideanSpace ℝ (Fin T)) 1
  have hB_meas : MeasurableSet (((y + ·) '' B) ∩ B) :=
    ((Homeomorph.addLeft y).isClosed_image.mpr isClosed_closedBall).measurableSet.inter
      measurableSet_closedBall
  have hpre : ellipsoidToUnitBall hP hs ⁻¹' (((y + ·) '' B) ∩ B) =
      ((fun w ↦ v + w) '' quadSet P) ∩ quadSet P := by
    ext w
    simp only [mem_preimage, mem_inter_iff, mem_image, B, mem_closedBall_zero_iff,
      mem_quadSet_iff_norm_ellipsoidToUnitBall_le_one hP hs]
    refine ⟨fun ⟨⟨x, hx, hxy⟩, hw⟩ ↦ ⟨⟨w - v, ?_, add_sub_cancel v w⟩, hw⟩,
      fun ⟨⟨w₀, hw₀, hw_eq⟩, hw⟩ ↦ ⟨⟨ellipsoidToUnitBall hP hs w₀, hw₀, ?_⟩, hw⟩⟩
    · rw [ellipsoidToUnitBall_sub hP hs w v]
      have hx_eq : ellipsoidToUnitBall hP hs w - y = x := by rw [← hxy]; abel
      rwa [hx_eq]
    · subst hw_eq
      have hsub := ellipsoidToUnitBall_sub hP hs (v + w₀) v
      rw [add_sub_cancel_left] at hsub; rw [hsub]; abel
  rw [← hpre, ← preimage_closedBall_ellipsoidToUnitBall hP hs,
    hvol _ hB_meas, hvol _ measurableSet_closedBall, ENNReal.mul_div_mul_left _ _ hc0 hctop]

/-- Strict contraction `quadSetOverlapRatio P lam < 1` when `0 < T`, `IsNoiseMatrix P`,
`0 < schurComp P`, and `0 < lam`. -/
theorem quadSetOverlapRatio_lt_one {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hT : 0 < T) (hP : IsNoiseMatrix P) (hs : 0 < schurComp P) {lam : ℝ} (hlam : 0 < lam) :
    quadSetOverlapRatio P lam < 1 := by
  have hscale_pos : 0 < ellipsoidMinScale P := ellipsoidMinScale_pos hP hT hs
  set δ : ℝ := min (1 / 4 : ℝ) (ellipsoidMinScale P * lam / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  have h4δ : 4 * δ ≤ ellipsoidMinScale P * lam := by
    linarith [min_le_right (1 / 4 : ℝ) (ellipsoidMinScale P * lam / 4)]
  have hδT_pos : 0 < δ ^ T := pow_pos hδ_pos T
  let e₀ : EuclideanSpace ℝ (Fin T) := EuclideanSpace.single ⟨0, hT⟩ 1
  have hne : (sphere (0 : EuclideanSpace ℝ (Fin T)) 1).Nonempty := ⟨e₀, by simp [e₀]⟩
  suffices hub : quadSetOverlapRatio P lam ≤ 1 - δ ^ T by linarith
  rw [quadSetOverlapRatio_def]; refine csSup_le (hne.image _) ?_
  rintro _ ⟨u, hu, rfl⟩; dsimp only
  have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  rw [quadSet_overlap_eq_closedBall_overlap hP hs (lam • u.ofLp)]
  set y : EuclideanSpace ℝ (Fin T) := ellipsoidNormEquiv hP hs (lam • u.ofLp)
  have hy_norm : ellipsoidMinScale P * lam ≤ ‖y‖ := by
    have h1 := ellipsoidMinScale_mul_norm_le hP hs (lam • u.ofLp)
    have h2 : ‖WithLp.toLp 2 (lam • u.ofLp)‖ = lam := by
      change ‖lam • u‖ = lam; rw [norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hlam.le]
    rwa [h2] at h1
  have hy_pos : 0 < ‖y‖ := (mul_pos hscale_pos hlam).trans_le hy_norm
  set e : EuclideanSpace ℝ (Fin T) := ‖y‖⁻¹ • y
  have he_norm : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hy_pos.ne']
  have hy_eq : y = ‖y‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hy_pos.ne']
  set B := closedBall (0 : EuclideanSpace ℝ (Fin T)) 1
  set C := ball ((-1 + δ) • e) δ
  have hC_sub : C ⊆ B := fun z hz ↦ by
    dsimp only [B, C] at hz ⊢; rw [mem_ball, dist_eq_norm] at hz; rw [mem_closedBall_zero_iff]
    calc ‖z‖ = ‖(z - (-1 + δ) • e) + (-1 + δ) • e‖ := by abel_nf
      _ ≤ ‖z - (-1 + δ) • e‖ + ‖(-1 + δ) • e‖ := norm_add_le _ _
      _ ≤ δ + |-1 + δ| * 1 := add_le_add hz.le (by rw [norm_smul, Real.norm_eq_abs, he_norm])
      _ = 1 := by rw [abs_of_neg (by linarith)]; ring
  have hinter_sub : ((y + ·) '' B) ∩ B ⊆ B \ C := by
    rintro z ⟨⟨x, hx, rfl⟩, hzB⟩; refine ⟨hzB, fun hzC ↦ ?_⟩
    dsimp only [B, C] at hx hzC
    rw [mem_closedBall_zero_iff] at hx; rw [mem_ball, dist_eq_norm] at hzC
    have hdist_eq : ‖(-1 + δ) • e - y‖ = 1 - δ + ‖y‖ := by
      conv_lhs => rw [hy_eq]
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, he_norm, mul_one, abs_of_neg (by linarith)]
      ring
    have htri : ‖(-1 + δ) • e - y‖ ≤ ‖(y + x) - (-1 + δ) • e‖ + ‖x‖ := by
      calc ‖(-1 + δ) • e - y‖ = ‖((-1 + δ) • e - (y + x)) + x‖ := by abel_nf
        _ ≤ ‖(-1 + δ) • e - (y + x)‖ + ‖x‖ := norm_add_le _ _
        _ = ‖(y + x) - (-1 + δ) • e‖ + ‖x‖ := by rw [norm_sub_rev]
    linarith
  have hVB0 : volume B ≠ 0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
  have hVBtop : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
  have hVB_eq : volume B = volume (ball (0 : EuclideanSpace ℝ (Fin T)) 1) := by
    simpa [B] using Measure.addHaar_unitClosedBall_eq_addHaar_unitBall (μ := volume)
  have hVC : volume C = ENNReal.ofReal (δ ^ T) * volume B := by
    rw [hVB_eq, Measure.addHaar_ball_of_pos volume ((-1 + δ) • e) hδ_pos]; simp
  have hle_diff : volume (((y + ·) '' B) ∩ B) ≤ volume B - volume C :=
    (measure_mono hinter_sub).trans
      (measure_sdiff hC_sub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne).le
  have hδT_le : δ ^ T ≤ 1 := pow_le_one₀ hδ_pos.le (by linarith)
  have hdiff_eq : volume B - volume C = ENNReal.ofReal (1 - δ ^ T) * volume B := by
    rw [hVC, ENNReal.ofReal_sub _ (pow_nonneg hδ_pos.le T), ENNReal.ofReal_one]
    simpa only [one_mul] using (ENNReal.sub_mul (a := 1) (b := ENNReal.ofReal (δ ^ T))
      (c := volume B) (fun _ _ ↦ hVBtop)).symm
  have hdiv_le : volume (((y + ·) '' B) ∩ B) / volume B ≤ ENNReal.ofReal (1 - δ ^ T) :=
    (ENNReal.div_le_div_right (hle_diff.trans_eq hdiff_eq) _).trans_eq
      (ENNReal.mul_div_cancel_right hVB0 hVBtop)
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hdiv_le

private lemma volume_translate_inter_le_of_convex {Z : Set (Fin T → ℝ)} (hZ : Convex ℝ Z)
    (v : Fin T → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    volume (((fun w ↦ v + w) '' Z) ∩ Z) ≤ volume (((fun w ↦ t • v + w) '' Z) ∩ Z) := by
  set s : Fin T → ℝ := ((1 - t) / 2) • v
  have hsub : ((fun w ↦ v + w) '' Z) ∩ Z ⊆
      (fun z ↦ z + (-s)) ⁻¹' (((fun w ↦ t • v + w) '' Z) ∩ Z) := by
    rintro z ⟨⟨w, hwZ, rfl⟩, hzZ⟩; dsimp only at hzZ ⊢
    set z' := (v + w) + (-s)
    have ha : 0 ≤ (1 + t) / 2 := by linarith
    have hb : 0 ≤ (1 - t) / 2 := by linarith
    have hz'1 : z' = ((1 + t) / 2) • (v + w) + ((1 - t) / 2) • w := by
      ext i; simp only [z', s, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hz'2 : z' - t • v = ((1 - t) / 2) • (v + w) + ((1 + t) / 2) • w := by
      ext i
      simp only [z', s, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
    refine ⟨⟨z' - t • v, ?_, add_sub_cancel (t • v) z'⟩, ?_⟩
    · rw [hz'2]; exact hZ hzZ hwZ hb ha (by ring)
    · change z' ∈ Z; rw [hz'1]; exact hZ hzZ hwZ ha hb (by ring)
  exact (measure_mono hsub).trans_eq (measure_preimage_add_right volume (-s) _)

/-- Single-step consistency probability bound: under uniform noise `X` on `quadSet P`, full row rank
`Φ.rank = k` with `a ≤ smallestSingularValue Φ` (`0 < a`), and parameter separation
`ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖` (`0 < ε`), the probability that `γ` remains consistent is at most
`quadSetOverlapRatio P (a * ε)`. -/
theorem prob_mem_consistentParams_le_quadSetOverlapRatio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Fin T → ℝ} {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hu : MeasureTheory.pdf.IsUniform X (quadSet P) μ volume)
    (hP : IsNoiseMatrix P) (hk : 0 < k) {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hrank : Φ.rank = k) {a : ℝ} (ha : 0 < a) (haΦ : a ≤ smallestSingularValue Φ)
    {γ γHat : Fin k → ℝ} {ε : ℝ} (hε : 0 < ε) (hεγ : ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖) :
    (μ {ω | γ ∈ consistentParams P (γHat ᵥ* Φ + X ω) Φ}).toReal ≤
      quadSetOverlapRatio P (a * ε) := by
  set v : Fin T → ℝ := (γ - γHat) ᵥ* Φ
  have hevent : {ω | γ ∈ consistentParams P (γHat ᵥ* Φ + X ω) Φ} =
      X ⁻¹' ((fun w ↦ v + w) '' quadSet P) := by
    ext ω; simp only [Set.mem_ofPred_eq, mem_consistentParams_iff, mem_preimage, mem_image]
    refine ⟨fun hw ↦ ⟨(γHat ᵥ* Φ + X ω) - γ ᵥ* Φ, hw, ?_⟩, ?_⟩
    · simp only [v, Matrix.sub_vecMul]; abel
    · rintro ⟨w, hw, hX⟩
      have heq : (γHat ᵥ* Φ + X ω) - γ ᵥ* Φ = w := by
        rw [← hX]; simp only [v, Matrix.sub_vecMul]; abel
      rwa [heq]
  have hmeas : MeasurableSet ((fun w ↦ v + w) '' quadSet P) :=
    ((Homeomorph.addLeft v).isClosed_image.mpr (isClosed_quadSet P)).measurableSet
  rw [hevent, hu.measure_preimage hmeas, inter_comm]
  have hv_norm : a * ε ≤ ‖WithLp.toLp 2 v‖ :=
    (mul_le_mul haΦ hεγ hε.le (smallestSingularValue_nonneg Φ)).trans
      (smallestSingularValue_mul_norm_le_norm_vecMul_of_rank_eq hrank (WithLp.toLp 2 (γ - γHat)))
  set r : ℝ := ‖WithLp.toLp 2 v‖
  have hr_pos : 0 < r := (mul_pos ha hε).trans_le hv_norm
  set u : EuclideanSpace ℝ (Fin T) := r⁻¹ • WithLp.toLp 2 v
  have hu_sphere : u ∈ sphere (0 : EuclideanSpace ℝ (Fin T)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact inv_mul_cancel₀ hr_pos.ne'
  set t : ℝ := (a * ε) / r
  have htv : t • v = (a * ε) • u.ofLp := by
    change ((a * ε) / r) • v = (a * ε) • (r⁻¹ • v); rw [smul_smul, div_eq_mul_inv]
  have hvol_le : volume (((fun w ↦ v + w) '' quadSet P) ∩ quadSet P) ≤
      volume (((fun w ↦ (a * ε) • u.ofLp + w) '' quadSet P) ∩ quadSet P) := by
    rw [← htv]; exact volume_translate_inter_le_of_convex hP.convex_quadSet v
      (div_nonneg (mul_nonneg ha.le hε.le) hr_pos.le) ((div_le_one hr_pos).mpr hv_norm)
  have hT : 0 < T := lt_of_lt_of_le hk (by simpa [hrank] using Φ.rank_le_width)
  have hs : 0 < schurComp P := schurComp_pos_of_isUniform_quadSet hT hP hu
  have hV0 : volume (quadSet P) ≠ 0 := (volume_quadSet_pos hT hP hs).ne'
  have hdiv_ne_top :
      volume (((fun w ↦ (a * ε) • u.ofLp + w) '' quadSet P) ∩ quadSet P) / volume (quadSet P) ≠
        ⊤ := ENNReal.div_ne_top
    ((measure_mono inter_subset_right).trans_lt (volume_quadSet_lt_top hP)).ne hV0
  exact (ENNReal.toReal_mono hdiv_ne_top (ENNReal.div_le_div_right hvol_le _)).trans
    (le_csSup (bddAbove_overlap_sphere P (a * ε)) ⟨u, hu_sphere, rfl⟩)

end OverlapRatio

/-! ### Support Function, Mean Width, Parameter Radius Bounds, and 1-Step SVD Contraction -/

section MeanWidthAndSVD
variable {k T : ℕ}

/-- Support function `h_K(u) = \sup_{x ∈ K} \langle u, x \rangle` on `EuclideanSpace ℝ (Fin k)`. -/
def supportFun (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) : ℝ :=
  sSup ((fun x ↦ @inner ℝ _ _ u x) '' K)
/-- Definitional expansion of `supportFun`. -/
lemma supportFun_def (K : Set (EuclideanSpace ℝ (Fin k))) (u : EuclideanSpace ℝ (Fin k)) :
    supportFun K u = sSup ((fun x ↦ @inner ℝ _ _ u x) '' K) := by rfl
/-- Support function of a singleton `{x}` evaluates to `\langle u, x \rangle`. -/
@[simp, grind =] theorem supportFun_singleton (x u : EuclideanSpace ℝ (Fin k)) :
    supportFun {x} u = @inner ℝ _ _ u x := by simp [supportFun_def]

/-- Ball-averaged mean width `\int h_K(u) \, d\nu(u)` with respect to the uniform probability law on
the Euclidean unit ball. -/
def meanWidth (K : Set (EuclideanSpace ℝ (Fin k))) : ℝ :=
  ∫ u, supportFun K u ∂(TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1)
/-- Definitional expansion of `meanWidth`. -/
lemma meanWidth_def (K : Set (EuclideanSpace ℝ (Fin k))) :
    meanWidth K = ∫ u, supportFun K u
      ∂(TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1) := by rfl
/-- Mean width of `{0}` vanishes. -/
@[simp, grind =] theorem meanWidth_singleton_zero :
    meanWidth ({0} : Set (EuclideanSpace ℝ (Fin k))) = 0 := by
  simp [meanWidth_def, supportFun_singleton]

/-- On bounded `K`, `(fun x ↦ ⟪u, x⟫) '' K` is bounded above. -/
theorem bddAbove_image_inner {K : Set (EuclideanSpace ℝ (Fin k))}
    (hBdd : Bornology.IsBounded K) (u : EuclideanSpace ℝ (Fin k)) :
    BddAbove ((fun x ↦ @inner ℝ _ _ u x) '' K) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hBdd
  refine ⟨‖u‖ * max R 0, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  exact (real_inner_le_norm u x).trans
    (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) (norm_nonneg u))
/-- Pointwise inner-product bound `⟪u, x⟫ ≤ supportFun K u` for `x ∈ K` when `K` is bounded. -/
theorem inner_le_supportFun {K : Set (EuclideanSpace ℝ (Fin k))}
    (hBdd : Bornology.IsBounded K) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ K)
    (u : EuclideanSpace ℝ (Fin k)) : @inner ℝ _ _ u x ≤ supportFun K u :=
  le_csSup (bddAbove_image_inner hBdd u) ⟨x, hx, rfl⟩
/-- Nonnegativity `0 ≤ supportFun K u` when `0 ∈ K` and `K` is bounded. -/
theorem supportFun_nonneg {K : Set (EuclideanSpace ℝ (Fin k))}
    (h0 : 0 ∈ K) (hBdd : Bornology.IsBounded K) (u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ supportFun K u := by simpa using inner_le_supportFun hBdd h0 u
/-- Radial upper bound `supportFun K u ≤ R₀ * ‖u‖` when `0 ∈ K` and `K ⊆ closedBall 0 R₀`. -/
theorem supportFun_le_of_subset_closedBall {K : Set (EuclideanSpace ℝ (Fin k))} {R₀ : ℝ}
    (h0 : 0 ∈ K) (hK : K ⊆ closedBall 0 R₀) (u : EuclideanSpace ℝ (Fin k)) :
    supportFun K u ≤ R₀ * ‖u‖ := by
  have hne : K.Nonempty := ⟨0, h0⟩
  rw [supportFun_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  calc @inner ℝ _ _ u x ≤ ‖u‖ * ‖x‖ := real_inner_le_norm u x
    _ ≤ ‖u‖ * R₀ := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp (hK hx)) (norm_nonneg u)
    _ = R₀ * ‖u‖ := mul_comm _ _
/-- Lipschitz estimate `|supportFun K u₁ - supportFun K u₂| ≤ R₀ * ‖u₁ - u₂‖` when `K.Nonempty` and
`K ⊆ closedBall 0 R₀`. -/
theorem abs_supportFun_sub_le {K : Set (EuclideanSpace ℝ (Fin k))} {R₀ : ℝ}
    (hne : K.Nonempty) (hK : K ⊆ closedBall 0 R₀) (u₁ u₂ : EuclideanSpace ℝ (Fin k)) :
    |supportFun K u₁ - supportFun K u₂| ≤ R₀ * ‖u₁ - u₂‖ := by
  have hBdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hK
  have hhalf : ∀ a b : EuclideanSpace ℝ (Fin k),
      supportFun K a ≤ supportFun K b + R₀ * ‖a - b‖ := fun a b ↦ by
    rw [supportFun_def]; refine csSup_le (hne.image _) ?_; rintro _ ⟨x, hx, rfl⟩; dsimp only
    have hxR : ‖x‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hK hx)
    have hsplit : @inner ℝ _ _ a x = @inner ℝ _ _ b x + @inner ℝ _ _ (a - b) x := by
      rw [inner_sub_left]; ring
    rw [hsplit]
    have h1 := inner_le_supportFun hBdd hx b
    have h2 : @inner ℝ _ _ (a - b) x ≤ R₀ * ‖a - b‖ :=
      (real_inner_le_norm (a - b) x).trans
        ((mul_le_mul_of_nonneg_left hxR (norm_nonneg _)).trans_eq (mul_comm _ _))
    linarith
  rw [abs_sub_le_iff]; refine ⟨by linarith [hhalf u₁ u₂], ?_⟩
  have h21 := hhalf u₂ u₁; rw [norm_sub_rev] at h21; linarith
/-- Continuity of `supportFun K` for any bounded set `K`. -/
theorem continuous_supportFun {K : Set (EuclideanSpace ℝ (Fin k))}
    (hBdd : Bornology.IsBounded K) : Continuous (supportFun K) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · have hconst : supportFun (∅ : Set (EuclideanSpace ℝ (Fin k))) = fun _ ↦ sSup ∅ := by
      ext u; simp [supportFun_def]
    rw [hconst]; exact continuous_const
  · obtain ⟨R, hR⟩ := hBdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin k))
    obtain ⟨x₀, hx₀⟩ := hne
    have hR0 : 0 ≤ R := (norm_nonneg x₀).trans (mem_closedBall_zero_iff.mp (hR hx₀))
    let L : NNReal := ⟨R, hR0⟩
    have hlip : LipschitzWith L (supportFun K) := LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact abs_supportFun_sub_le ⟨x₀, hx₀⟩ hR u₁ u₂
    exact hlip.continuous
/-- Integrability of `supportFun K` under `TauCeti.Probability.uniformBallMeasure 0 1` for any
bounded set `K`. -/
theorem integrable_supportFun {K : Set (EuclideanSpace ℝ (Fin k))}
    (hBdd : Bornology.IsBounded K) :
    Integrable (supportFun K)
      (TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1) := by
  rw [TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero]
  have hcont := continuous_supportFun hBdd
  have hKball : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) 1
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hKball.image hcont).isBounded
  exact ProbabilityTheory.integrable_cond_of_norm_le hcont.aestronglyMeasurable
    fun u hu ↦ hM _ ⟨u, ball_subset_closedBall hu, rfl⟩
/-- Monotonicity of `supportFun` on nonempty bounded sets. -/
theorem supportFun_mono {K₁ K₂ : Set (EuclideanSpace ℝ (Fin k))}
    (hne : K₁.Nonempty) (hsub : K₁ ⊆ K₂) (hBdd : Bornology.IsBounded K₂)
    (u : EuclideanSpace ℝ (Fin k)) : supportFun K₁ u ≤ supportFun K₂ u :=
  csSup_le_csSup (bddAbove_image_inner hBdd u) (hne.image _) (image_mono hsub)

/-- Nonnegativity `0 ≤ meanWidth K` when `0 ∈ K` and `K` is bounded. -/
theorem meanWidth_nonneg {K : Set (EuclideanSpace ℝ (Fin k))}
    (h0 : 0 ∈ K) (hBdd : Bornology.IsBounded K) : 0 ≤ meanWidth K :=
  integral_nonneg fun u ↦ supportFun_nonneg h0 hBdd u
/-- Upper bound `meanWidth K ≤ R₀` when `0 ∈ K` and `K ⊆ closedBall 0 R₀`. -/
theorem meanWidth_le_of_subset_closedBall {K : Set (EuclideanSpace ℝ (Fin k))} {R₀ : ℝ}
    (h0 : 0 ∈ K) (hK : K ⊆ closedBall 0 R₀) : meanWidth K ≤ R₀ := by
  let ν := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_uniformBallMeasure zero_le_one
  have hR₀ : 0 ≤ R₀ := (norm_nonneg (0 : EuclideanSpace ℝ (Fin k))).trans
    (mem_closedBall_zero_iff.mp (hK h0))
  have hae : ∀ᵐ u ∂ν, supportFun K u ≤ R₀ := by
    filter_upwards [TauCeti.Probability.ae_mem_closedBall_uniformBallMeasure
      (0 : EuclideanSpace ℝ (Fin k)) 1] with u hu
    have hu_norm : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
    exact (supportFun_le_of_subset_closedBall h0 hK u).trans (by nlinarith)
  calc meanWidth K ≤ ∫ _, R₀ ∂ν :=
        integral_mono_ae (integrable_supportFun (Metric.isBounded_closedBall.subset hK))
          (integrable_const R₀) hae
    _ = R₀ := by simp [probReal_univ]
/-- Set-inclusion monotonicity of `meanWidth` when `0 ∈ K₁`, `K₁ ⊆ K₂`, and `K₂` is bounded. -/
theorem meanWidth_mono {K₁ K₂ : Set (EuclideanSpace ℝ (Fin k))}
    (h0 : 0 ∈ K₁) (hsub : K₁ ⊆ K₂) (hBdd : Bornology.IsBounded K₂) :
    meanWidth K₁ ≤ meanWidth K₂ :=
  integral_mono (integrable_supportFun (hBdd.subset hsub)) (integrable_supportFun hBdd)
    (supportFun_mono ⟨0, h0⟩ hsub hBdd)
/-- Linear-isometry covariance `supportFun (V '' K) u = supportFun K (V.symm u)`. -/
theorem supportFun_image_linearIsometryEquiv (V : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin k)) (K : Set (EuclideanSpace ℝ (Fin k)))
    (u : EuclideanSpace ℝ (Fin k)) :
    supportFun (V '' K) u = supportFun K (V.symm u) := by
  rw [supportFun_def, supportFun_def, image_image]
  congr 2; ext x; rw [← V.inner_map_map (V.symm u) x, V.apply_symm_apply]
/-- Orthogonal invariance of `meanWidth` under any linear isometric equivalence `V`. -/
theorem meanWidth_image_linearIsometryEquiv (V : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ]
    EuclideanSpace ℝ (Fin k)) (K : Set (EuclideanSpace ℝ (Fin k))) :
    meanWidth (V '' K) = meanWidth K := by
  let ν := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1
  have hmap : ν.map V.symm = ν := by
    simpa [ν] using V.symm.map_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1
  change (∫ u, supportFun (V '' K) u ∂ν) = ∫ u, supportFun K u ∂ν
  simp_rw [supportFun_image_linearIsometryEquiv V K]
  conv_rhs => rw [← hmap]
  exact (integral_map_equiv V.symm.toHomeomorph.toMeasurableEquiv (supportFun K)).symm

/-- Centered Euclidean parameter set
`\{ \mathrm{toLp}_2(\gamma - \hat{\gamma}) \mid \gamma \in \Gamma \}`. -/
def shiftedParamSet (γHat : Fin k → ℝ) (Γ : Set (Fin k → ℝ)) : Set (EuclideanSpace ℝ (Fin k)) :=
  (fun γ ↦ WithLp.toLp 2 (γ - γHat)) '' Γ
/-- Definitional expansion of `shiftedParamSet`. -/
lemma shiftedParamSet_def (γHat : Fin k → ℝ) (Γ : Set (Fin k → ℝ)) :
    shiftedParamSet γHat Γ = (fun γ ↦ WithLp.toLp 2 (γ - γHat)) '' Γ := by rfl
/-- Membership characterization `x ∈ shiftedParamSet γHat Γ ↔ x.ofLp + γHat ∈ Γ`. -/
@[simp, grind =] theorem mem_shiftedParamSet_iff {γHat : Fin k → ℝ} {Γ : Set (Fin k → ℝ)}
    {x : EuclideanSpace ℝ (Fin k)} :
    x ∈ shiftedParamSet γHat Γ ↔ x.ofLp + γHat ∈ Γ := by
  rw [shiftedParamSet_def]
  refine ⟨?_, fun hx ↦ ⟨x.ofLp + γHat, hx, by simp⟩⟩
  rintro ⟨γ, hγ, rfl⟩; simpa using hγ
/-- When `γHat ∈ Γ`, the origin belongs to `shiftedParamSet γHat Γ`. -/
theorem zero_mem_shiftedParamSet {γHat : Fin k → ℝ} {Γ : Set (Fin k → ℝ)} (hγ : γHat ∈ Γ) :
    (0 : EuclideanSpace ℝ (Fin k)) ∈ shiftedParamSet γHat Γ := by simpa using hγ
/-- Intersection compatibility of `shiftedParamSet`. -/
theorem shiftedParamSet_inter (γHat : Fin k → ℝ) (Γ₁ Γ₂ : Set (Fin k → ℝ)) :
    shiftedParamSet γHat (Γ₁ ∩ Γ₂) = shiftedParamSet γHat Γ₁ ∩ shiftedParamSet γHat Γ₂ := by
  ext x; simp
/-- Compactness of `shiftedParamSet γHat Γ` when `Γ` is compact. -/
theorem isCompact_shiftedParamSet (γHat : Fin k → ℝ) {Γ : Set (Fin k → ℝ)} (hΓ : IsCompact Γ) :
    IsCompact (shiftedParamSet γHat Γ) :=
  hΓ.image ((PiLp.continuous_toLp 2 _).comp (continuous_id.sub continuous_const))
/-- Convexity of `shiftedParamSet γHat Γ` when `Γ` is convex. -/
theorem convex_shiftedParamSet (γHat : Fin k → ℝ) {Γ : Set (Fin k → ℝ)} (hΓ : Convex ℝ Γ) :
    Convex ℝ (shiftedParamSet γHat Γ) := by
  intro x hx y hy a b ha hb hab; rw [mem_shiftedParamSet_iff] at hx hy ⊢
  have hcomb : (a • x + b • y).ofLp + γHat = a • (x.ofLp + γHat) + b • (y.ofLp + γHat) := by
    calc (a • x + b • y).ofLp + γHat = a • x.ofLp + b • y.ofLp + (a + b) • γHat := by
          rw [hab, one_smul]; rfl
      _ = a • (x.ofLp + γHat) + b • (y.ofLp + γHat) := by rw [add_smul, smul_add, smul_add]; abel
  rw [hcomb]; exact hΓ hx hy ha hb hab
/-- Inclusion `shiftedParamSet γHat Γ ⊆ closedBall 0 R₀` from a Euclidean radius bound. -/
theorem shiftedParamSet_subset_closedBall {γHat : Fin k → ℝ} {Γ : Set (Fin k → ℝ)} {R₀ : ℝ}
    (hR₀ : ∀ γ ∈ Γ, ‖WithLp.toLp 2 (γ - γHat)‖ ≤ R₀) :
    shiftedParamSet γHat Γ ⊆ closedBall 0 R₀ := by
  rintro _ ⟨γ, hγ, rfl⟩; exact mem_closedBall_zero_iff.mpr (hR₀ γ hγ)

/-- Pointwise uncertainty decomposition via `supportFun` on `shiftedParamSet γHat Γ`. -/
theorem uncertainty_eq_supportFun_add {n : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin n) → ℝ)
    {γHat : Fin k → ℝ} {Γ : Set (Fin k → ℝ)} (hγHat : γHat ∈ Γ) (hBdd : Bornology.IsBounded Γ)
    (z : EuclideanSpace ℝ (Fin n)) :
    uncertainty φ Γ z =
      supportFun (shiftedParamSet γHat Γ) (WithLp.toLp 2 (basisVec φ z)) +
        supportFun (shiftedParamSet γHat Γ) (-WithLp.toLp 2 (basisVec φ z)) := by
  set b : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (basisVec φ z)
  set K := shiftedParamSet γHat Γ
  have hne : Γ.Nonempty := ⟨γHat, hγHat⟩
  have hKBdd : Bornology.IsBounded K := by
    obtain ⟨R, hR⟩ := hBdd.subset_closedBall γHat
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin k)))
      (r := max R 0 * Real.sqrt k)).subset ?_
    rintro _ ⟨γ, hγ, rfl⟩; rw [mem_closedBall_zero_iff]
    have hpi : ‖γ - γHat‖ ≤ max R 0 :=
      (mem_closedBall_iff_norm.mp (hR hγ)).trans (le_max_left R 0)
    have hsq : ‖WithLp.toLp 2 (γ - γHat)‖ ^ 2 ≤ (max R 0 * Real.sqrt k) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
      exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _)
        ((norm_le_pi_norm (γ - γHat) i).trans hpi) 2).trans_eq (by simp [mul_comm])
    exact le_of_sq_le_sq hsq (by positivity)
  have hin_pos : ∀ γ : Fin k → ℝ,
      @inner ℝ _ _ b (WithLp.toLp 2 (γ - γHat)) = paramFun φ γ z - paramFun φ γHat z := fun γ ↦ by
    rw [← paramFun_sub, paramFun_def, PiLp.inner_apply]; simp [b, dotProduct, mul_comm]
  have hin_neg : ∀ γ : Fin k → ℝ,
      @inner ℝ _ _ (-b) (WithLp.toLp 2 (γ - γHat)) =
        paramFun φ γHat z - paramFun φ γ z := fun γ ↦ by
    rw [inner_neg_left, hin_pos γ]; ring
  have hKne : K.Nonempty := ⟨0, zero_mem_shiftedParamSet hγHat⟩
  have hup : phiUpper φ Γ z = paramFun φ γHat z + supportFun K b := by
    refine le_antisymm ?_ ?_
    · rw [phiUpper_le_iff φ hBdd hne z]; intro γ hγ
      linarith [inner_le_supportFun hKBdd (⟨γ, hγ, rfl⟩ : WithLp.toLp 2 (γ - γHat) ∈ K) b,
        hin_pos γ]
    · rw [← le_sub_iff_add_le', supportFun_def]; refine csSup_le (hKne.image _) ?_
      rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; dsimp only
      linarith [paramFun_le_phiUpper φ hBdd hγ z, hin_pos γ]
  have hlo : phiLower φ Γ z = paramFun φ γHat z - supportFun K (-b) := by
    refine le_antisymm ?_ ?_
    · have hsup : supportFun K (-b) ≤ paramFun φ γHat z - phiLower φ Γ z := by
        rw [supportFun_def]; refine csSup_le (hKne.image _) ?_
        rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩; dsimp only
        linarith [phiLower_le_paramFun φ hBdd hγ z, hin_neg γ]
      linarith
    · rw [le_phiLower_iff φ hBdd hne z]; intro γ hγ
      linarith [inner_le_supportFun hKBdd (⟨γ, hγ, rfl⟩ : WithLp.toLp 2 (γ - γHat) ∈ K) (-b),
        hin_neg γ]
  rw [uncertainty_def, hup, hlo]; ring

/-- Deterministic Euclidean radius bound
`2 * \sqrt{(P \mid P_{22}) / \lambda_{\min}(-P_{22})} / |a|` for consistent parameters under
singular-value excitation `a`. -/
def paramRadiusBound (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (a : ℝ) : ℝ :=
  2 * Real.sqrt (schurComp P / minNegBlock22Eigenvalue P) / |a|
/-- Definitional expansion of `paramRadiusBound`. -/
lemma paramRadiusBound_def (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (a : ℝ) :
    paramRadiusBound P a = 2 * Real.sqrt (schurComp P / minNegBlock22Eigenvalue P) / |a| := by rfl
/-- At `a = 0`, `paramRadiusBound P 0 = 0`. -/
@[simp, grind =] lemma paramRadiusBound_zero_right (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) :
    paramRadiusBound P 0 = 0 := by simp [paramRadiusBound_def]
/-- Nonnegativity of `paramRadiusBound P a`. -/
theorem paramRadiusBound_nonneg (P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ) (a : ℝ) :
    0 ≤ paramRadiusBound P a := by rw [paramRadiusBound_def]; positivity

/-- Deterministic parameter radius bound: if `IsNoiseMatrix P`, `0 < a`, `Φ.rank = k`,
`a ≤ smallestSingularValue Φ`, and `w₀ ∈ quadSet P`, then every
`γ ∈ consistentParams P (γHat ᵥ* Φ + w₀) Φ` satisfies
`‖WithLp.toLp 2 (γ - γHat)‖ ≤ paramRadiusBound P a`. -/
theorem norm_sub_le_paramRadiusBound {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ}
    (hP : IsNoiseMatrix P) {a : ℝ} (ha : 0 < a) {Φ : Matrix (Fin k) (Fin T) ℝ}
    (hrank : Φ.rank = k) (haΦ : a ≤ smallestSingularValue Φ)
    {w₀ : Fin T → ℝ} (hw₀ : w₀ ∈ quadSet P) {γ γHat : Fin k → ℝ}
    (hγ : γ ∈ consistentParams P (γHat ᵥ* Φ + w₀) Φ) :
    ‖WithLp.toLp 2 (γ - γHat)‖ ≤ paramRadiusBound P a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : WithLp.toLp 2 (γ - γHat) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]; exact paramRadiusBound_nonneg P a
  · have hT : 0 < T := lt_of_lt_of_le hk (by simpa [hrank] using Φ.rank_le_width)
    have hlam_pos : 0 < minNegBlock22Eigenvalue P :=
      minNegBlock22Eigenvalue_pos hP.neg_block22_posDef hT
    set u : Fin T → ℝ := (γ - γHat) ᵥ* Φ
    have hw₁ : w₀ - u ∈ quadSet P := by
      rw [mem_consistentParams_iff] at hγ
      have heq : (γHat ᵥ* Φ + w₀) - γ ᵥ* Φ = w₀ - u := by simp only [u, Matrix.sub_vecMul]; abel
      rwa [heq] at hγ
    set Q := -block22 P
    have hQsymm : Q.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_neg, (block22_isSymm_of_isSymm hP.isSymm).eq]
    set x := w₀ - lseParam P; set y := w₀ - u - lseParam P
    have hx_le := (mem_quadSet_iff_lseParam hP.isSymm hP.neg_block22_posDef).mp hw₀
    have hy_le := (mem_quadSet_iff_lseParam hP.isSymm hP.neg_block22_posDef).mp hw₁
    have hu_eq : u = x - y := by dsimp only [x, y]; abel
    have hxy : y ⬝ᵥ Q *ᵥ x = x ⬝ᵥ Q *ᵥ y := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQsymm.eq]
    have hpar : (x - y) ⬝ᵥ Q *ᵥ (x - y) + (x + y) ⬝ᵥ Q *ᵥ (x + y) =
        2 * (x ⬝ᵥ Q *ᵥ x) + 2 * (y ⬝ᵥ Q *ᵥ y) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
        dotProduct_add, dotProduct_sub, hxy]; ring
    have hsum_nn : 0 ≤ (x + y) ⬝ᵥ Q *ᵥ (x + y) := by
      simpa only [star_trivial] using hP.neg_block22_posDef.posSemidef.dotProduct_mulVec_nonneg _
    have hu_dot : minNegBlock22Eigenvalue P * (u ⬝ᵥ u) ≤ 4 * schurComp P :=
      (minNegBlock22Eigenvalue_mul_dotProduct_le hP.neg_block22_posDef.isHermitian u).trans
        (by rw [hu_eq]; linarith)
    have hu_norm2 : ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
    have hδ_le : a * ‖WithLp.toLp 2 (γ - γHat)‖ ≤ ‖WithLp.toLp 2 u‖ :=
      (mul_le_mul_of_nonneg_right haΦ (norm_nonneg _)).trans
        (smallestSingularValue_mul_norm_le_norm_vecMul_of_rank_eq hrank _)
    have hsq_bound : ‖WithLp.toLp 2 (γ - γHat)‖ ^ 2 ≤ (paramRadiusBound P a) ^ 2 := by
      rw [paramRadiusBound_def, abs_of_pos ha, div_pow, mul_pow,
        Real.sq_sqrt (div_nonneg hP.schurComp_nonneg hlam_pos.le), le_div_iff₀ (sq_pos_of_pos ha),
        mul_div_assoc', le_div_iff₀ hlam_pos]
      have hsq := pow_le_pow_left₀ (by positivity) hδ_le 2
      rw [mul_pow, hu_norm2] at hsq
      linarith [mul_le_mul_of_nonneg_left hsq hlam_pos.le]
    exact le_of_sq_le_sq hsq_bound (paramRadiusBound_nonneg P a)

private lemma toLin_singular_apply_coord {m n : ℕ} (hmn : m ≤ n) (d : ℕ → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (Matrix.toLin (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (Matrix.of fun (j : Fin n) (r : Fin m) ↦ if (j : ℕ) = r then d r else 0) y)
      ⟨i, i.2.trans_le hmn⟩ = d i * y i := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  let f := EuclideanSpace.basisFun (Fin n) ℝ
  have hy : y = ∑ r : Fin m, y r • e r := by
    conv_lhs => rw [← e.sum_repr' y]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [EuclideanSpace.basisFun_inner]
  conv_lhs => rw [hy, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : (∑ r : Fin m, ((Matrix.toLin e.toBasis f.toBasis
      (Matrix.of fun (j : Fin n) (r : Fin m) ↦ if (j : ℕ) = r then d r else 0)) (y r • e r))
      ⟨i, i.2.trans_le hmn⟩) = ∑ r : Fin m, if r = i then d i * y i else 0 := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, Matrix.toLin_of_ite_val_eq_apply e f d r]
    have hr : (r : ℕ) < n := r.2.trans_le hmn
    simp only [hr, ↓reduceDIte, f, EuclideanSpace.basisFun_apply]
    by_cases hri : r = i
    · subst hri; simp [mul_comm]
    · simp [hri, show (⟨i, i.2.trans_le hmn⟩ : Fin n) ≠ ⟨r, hr⟩ from
        fun h' ↦ hri (Fin.ext (Fin.ext_iff.mp h').symm)]
  rw [hsum, Finset.sum_ite_eq' Finset.univ i]; simp

private lemma meanWidth_drop_of_coord_cap (hk : 0 < k) {R₀ η : ℝ} (hR₀ : 0 ≤ R₀) (hη : 0 < η)
    {K' K'_w : Set (EuclideanSpace ℝ (Fin k))} (h0_w : 0 ∈ K'_w) (hsub : K'_w ⊆ K')
    (hK'_comp : IsCompact K') (hK'_ball : K' ⊆ closedBall 0 R₀)
    (i₀ : Fin k) (hex : ∃ y ∈ K', η ≤ y i₀) (hcap : ∀ y ∈ K'_w, y i₀ ≤ η / 2) :
    let r₀ := min (1 / 4 : ℝ) (η / (16 * (R₀ + 1)))
    (η / 8) * r₀ ^ k ≤ meanWidth K' - meanWidth K'_w := by
  intro r₀
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
  have hr₀_le1 : r₀ ≤ 1 / 4 := min_le_left _ _
  have hr₀R₀ : r₀ * R₀ ≤ η / 16 :=
    (mul_le_mul (min_le_right _ _) (by linarith : R₀ ≤ R₀ + 1) hR₀
      (by positivity)).trans_eq (by field_simp)
  obtain ⟨y_far, hy_far, hη_far⟩ := hex
  obtain ⟨y_max, hy_max, hmax⟩ := hK'_comp.exists_isMaxOn ⟨y_far, hy_far⟩
    (PiLp.continuous_apply 2 _ i₀).continuousOn
  set M₀ : ℝ := y_max i₀
  have hη_M₀ : η ≤ M₀ := hη_far.trans (hmax hy_far)
  have hK'_bdd : Bornology.IsBounded K' := Metric.isBounded_closedBall.subset hK'_ball
  let e₀ : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single i₀ 1
  set u_c : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • e₀
  set U_cap : Set (EuclideanSpace ℝ (Fin k)) := ball u_c r₀
  have hU_sub : U_cap ⊆ ball (0 : EuclideanSpace ℝ (Fin k)) 1 := fun u hu ↦ by
    rw [mem_ball, dist_eq_norm] at hu; rw [mem_ball_zero_iff]
    have huc : ‖u_c‖ = (1 / 2 : ℝ) * 1 := by simp [u_c, e₀, norm_smul]
    linarith [(congrArg norm (by abel : u = (u - u_c) + u_c)).trans_le (norm_add_le _ _)]
  have hKne_w : K'_w.Nonempty := ⟨0, h0_w⟩
  have hgap_on_cap : ∀ u ∈ U_cap, η / 8 ≤ supportFun K' u - supportFun K'_w u := fun u hu ↦ by
    set h : EuclideanSpace ℝ (Fin k) := u - u_c
    have hh : ‖h‖ ≤ r₀ := (mem_ball.mp hu).le
    have hu_split : ∀ y : EuclideanSpace ℝ (Fin k),
        @inner ℝ _ _ u y = (1 / 2 : ℝ) * y i₀ + @inner ℝ _ _ h y := fun y ↦ by
      have hu_eq : u = u_c + h := by dsimp only [h]; abel
      rw [hu_eq, inner_add_left, inner_smul_left]; simp [e₀, EuclideanSpace.inner_single_left]
    have hlow : (1 / 2 : ℝ) * M₀ - η / 16 ≤ supportFun K' u := by
      have h1 := inner_le_supportFun hK'_bdd hy_max u; rw [hu_split y_max] at h1
      have h2 : -(@inner ℝ _ _ h y_max) ≤ η / 16 :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm h y_max).trans
          ((mul_le_mul hh (mem_closedBall_zero_iff.mp (hK'_ball hy_max))
            (norm_nonneg _) hr₀_pos.le).trans hr₀R₀))
      linarith
    have hhigh : supportFun K'_w u ≤ (1 / 2 : ℝ) * (M₀ - η / 2) + η / 16 := by
      rw [supportFun_def]; refine csSup_le (hKne_w.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; dsimp only; rw [hu_split y]
      have hy_cap : y i₀ ≤ M₀ - η / 2 := (hcap y hy).trans (by linarith)
      have hy_in : @inner ℝ _ _ h y ≤ η / 16 :=
        (real_inner_le_norm h y).trans
          ((mul_le_mul hh (mem_closedBall_zero_iff.mp (hK'_ball (hsub hy)))
            (norm_nonneg _) hr₀_pos.le).trans hr₀R₀)
      linarith
    linarith
  let ν := TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin k)) 1
  have hint1 := integrable_supportFun hK'_bdd
  have hint2 := integrable_supportFun (hK'_bdd.subset hsub)
  have hdiff_int : meanWidth K' - meanWidth K'_w =
      ∫ u, (supportFun K' u - supportFun K'_w u) ∂ν := by
    rw [meanWidth_def, meanWidth_def, ← integral_sub hint1 hint2]
  have hind_le : ∀ u, U_cap.indicator (fun _ ↦ η / 8) u ≤
      supportFun K' u - supportFun K'_w u := fun u ↦ by
    by_cases hu : u ∈ U_cap
    · simpa [hu] using hgap_on_cap u hu
    · simp only [hu, not_false_eq_true, indicator_of_notMem, sub_nonneg]
      exact supportFun_mono hKne_w hsub hK'_bdd u
  have hind_int : Integrable (U_cap.indicator (fun _ ↦ η / 8)) ν :=
    (integrable_const (η / 8)).indicator measurableSet_ball
  have hν_cap : (ν U_cap).toReal = r₀ ^ k := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hVB0 : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ 0 :=
      (measure_ball_pos volume _ zero_lt_one).ne'
    have hVBtop : volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hmeas : ν U_cap = ENNReal.ofReal (r₀ ^ k) := by
      rw [TauCeti.Probability.uniformBallMeasure_apply one_ne_zero, inter_eq_right.mpr hU_sub,
        Measure.addHaar_ball_of_pos volume u_c hr₀_pos, finrank_euclideanSpace_fin,
        ENNReal.mul_div_cancel_right hVB0 hVBtop]
    rw [hmeas, ENNReal.toReal_ofReal (pow_nonneg hr₀_pos.le k)]
  rw [hdiff_int]
  calc (η / 8) * r₀ ^ k
      = ∫ u, U_cap.indicator (fun _ ↦ η / 8) u ∂ν := by
          rw [integral_indicator measurableSet_ball, setIntegral_const, measureReal_def,
            smul_eq_mul, hν_cap, mul_comm]
    _ ≤ ∫ u, (supportFun K' u - supportFun K'_w u) ∂ν :=
          integral_mono hind_int (hint1.sub hint2) hind_le

/-- Uniform one-step SVD mean-width contraction: given `0 < k`, `IsNoiseMatrix P`,
`0 < schurComp P`, `0 < a`, `0 ≤ R₀`, and `0 < ε`, there exist positive constants `p₀ > 0` and
`d₀ > 0` (independent of `γHat`, `Γ`, and `Φ`) such that for every compact convex parameter set
`Γ` of radius at most `R₀` around `γHat ∈ Γ` containing some parameter at Euclidean distance at
least `ε` from `γHat`, and every `Φ` with `Φ.rank = k` and `a ≤ smallestSingularValue Φ`, the
updated mean width never increases on `quadSet P` and drops by at least `d₀` on a measurable event
`E_good ⊆ openQuadSet P` of conditional probability at least `p₀`. -/
theorem exists_good_event_meanWidth_drop (hk : 0 < k)
    {P : Matrix (Unit ⊕ Fin T) (Unit ⊕ Fin T) ℝ} (hP : IsNoiseMatrix P) (hs : 0 < schurComp P)
    {a R₀ ε : ℝ} (ha : 0 < a) (hR₀ : 0 ≤ R₀) (hε : 0 < ε) :
    ∃ p₀ > 0, ∃ d₀ > 0,
      ∀ (γHat : Fin k → ℝ) (Γ : Set (Fin k → ℝ)),
        IsCompact Γ → Convex ℝ Γ → γHat ∈ Γ →
        (∀ γ ∈ Γ, ‖WithLp.toLp 2 (γ - γHat)‖ ≤ R₀) →
        (∃ γ ∈ Γ, ε ≤ ‖WithLp.toLp 2 (γ - γHat)‖) →
        ∀ (Φ : Matrix (Fin k) (Fin T) ℝ),
          Φ.rank = k → a ≤ smallestSingularValue Φ →
          (∀ w ∈ quadSet P,
            meanWidth (shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ)) ≤
              meanWidth (shiftedParamSet γHat Γ)) ∧
          ∃ E_good : Set (Fin T → ℝ),
            E_good ⊆ openQuadSet P ∧ MeasurableSet E_good ∧
            p₀ ≤ ((volume[|quadSet P]) E_good).toReal ∧
            ∀ w ∈ E_good,
              d₀ ≤ meanWidth (shiftedParamSet γHat Γ) -
                meanWidth (shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun _ _ _ _ _ _ _ Φ hrank _ ↦ ?_⟩
    exfalso; have hle : k ≤ 0 := by simpa [hrank] using Φ.rank_le_width
    omega
  · set η : ℝ := ε / Real.sqrt k
    have hη : 0 < η := div_pos hε (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk))
    have hscale : 0 < ellipsoidMinScale P := ellipsoidMinScale_pos hP hT hs
    set τ : ℝ := (1 / 4 : ℝ) * min (ellipsoidMinScale P * a * η) 1
    have hτ_pos : 0 < τ := mul_pos (by norm_num) (lt_min (by positivity) zero_lt_one)
    have hτ_le : τ ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (mul_one _)
    set r₀ : ℝ := min (1 / 4 : ℝ) (η / (16 * (R₀ + 1)))
    have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (by positivity)
    refine ⟨τ ^ T, pow_pos hτ_pos T, (η / 8) * r₀ ^ k,
      mul_pos (by positivity) (pow_pos hr₀_pos k), ?_⟩
    intro γHat Γ hΓ_comp hΓ_conv hγHat hΓ_R₀ ⟨γ_far, hγ_far, hε_far⟩ Φ hrank haΦ
    have hkT : k ≤ T := by simpa [hrank] using Φ.rank_le_width
    set K := shiftedParamSet γHat Γ
    have hK_comp : IsCompact K := isCompact_shiftedParamSet γHat hΓ_comp
    have hK_conv : Convex ℝ K := convex_shiftedParamSet γHat hΓ_conv
    have hK_ball : K ⊆ closedBall 0 R₀ := shiftedParamSet_subset_closedBall hΓ_R₀
    have hK_bdd : Bornology.IsBounded K := Metric.isBounded_closedBall.subset hK_ball
    refine ⟨fun w hw ↦ meanWidth_mono
      (zero_mem_shiftedParamSet ⟨hγHat, trueParam_mem_consistentParams hw rfl⟩)
      (image_mono inter_subset_left) hK_bdd, ?_⟩
    let A : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin T) :=
      { toFun := fun x ↦ ellipsoidNormEquiv hP hs (x.ofLp ᵥ* Φ)
        map_add' := fun x y ↦ by simp [Matrix.add_vecMul]
        map_smul' := fun c x ↦ by simp [Matrix.smul_vecMul] }
    have hA_lower : ∀ x : EuclideanSpace ℝ (Fin k),
        (ellipsoidMinScale P * a) * ‖x‖ ≤ ‖A x‖ := fun x ↦
      (mul_assoc _ _ _).trans_le <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right haΦ (norm_nonneg x))
          hscale.le).trans <|
          (mul_le_mul_of_nonneg_left
            (smallestSingularValue_mul_norm_le_norm_vecMul_of_rank_eq hrank x) hscale.le).trans
            (ellipsoidMinScale_mul_norm_le hP hs (x.ofLp ᵥ* Φ))
    have hσ_lower : ∀ i : Fin k, ellipsoidMinScale P * a ≤ A.singularValues i := fun i ↦ by
      let idx : Fin (finrank ℝ (EuclideanSpace ℝ (Fin k))) :=
        Fin.cast finrank_euclideanSpace_fin.symm i
      have h1 := hA_lower (A.rightSingularBasis idx)
      rwa [A.rightSingularBasis.orthonormal.1 idx, mul_one,
        A.norm_apply_rightSingularBasis idx] at h1
    let e := EuclideanSpace.basisFun (Fin k) ℝ
    let f := EuclideanSpace.basisFun (Fin T) ℝ
    obtain ⟨U₀, V₀, hSVD⟩ := A.exists_linearIsometryEquiv_eq_comp_toLin_comp e f
    set d_far : ℝ := ‖WithLp.toLp 2 (γ_far - γHat)‖
    have hd_pos : 0 < d_far := hε.trans_le hε_far
    set x_far : EuclideanSpace ℝ (Fin k) := (ε / d_far) • WithLp.toLp 2 (γ_far - γHat)
    have hx_far_mem : x_far ∈ K := by
      have hcomb := hK_conv (zero_mem_shiftedParamSet hγHat) ⟨γ_far, hγ_far, rfl⟩
        (sub_nonneg.mpr ((div_le_one hd_pos).mpr hε_far)) (div_nonneg hε.le hd_pos.le)
        (sub_add_cancel 1 (ε / d_far))
      simpa [x_far] using hcomb
    have hx_far_norm : ‖x_far‖ = ε := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hd_pos.le), div_mul_cancel₀ _ hd_pos.ne']
    have hex_coord : ∃ i₀ : Fin k, η ≤ |(V₀ x_far) i₀| := by
      by_contra hnot; push Not at hnot
      have hsq_lt : ‖V₀ x_far‖ ^ 2 < ε ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hne_univ : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        calc ∑ i : Fin k, ‖(V₀ x_far) i‖ ^ 2
            < ∑ _ : Fin k, η ^ 2 := Finset.sum_lt_sum_of_nonempty hne_univ fun i _ ↦ by
              rw [Real.norm_eq_abs]; exact pow_lt_pow_left₀ (hnot i) (abs_nonneg _) two_ne_zero
          _ = (k : ℝ) * (ε / Real.sqrt k) ^ 2 := by simp [η]
          _ = ε ^ 2 := by
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg k),
                mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')]
      rw [V₀.norm_map, hx_far_norm] at hsq_lt; exact hsq_lt.false
    obtain ⟨i₀, hi₀⟩ := hex_coord
    have hU₀A : ∀ x : EuclideanSpace ℝ (Fin k),
        (U₀.symm (A x)) ⟨i₀, i₀.2.trans_le hkT⟩ = A.singularValues i₀ * (V₀ x) i₀ := fun x ↦ by
      have hAx : U₀.symm (A x) = Matrix.toLin e.toBasis f.toBasis
          (Matrix.of fun (j : Fin T) (r : Fin k) ↦
            if (j : ℕ) = r then A.singularValues r else 0) (V₀ x) := by
        conv_lhs => rw [hSVD]; simp
      rw [hAx]; exact toLin_singular_apply_coord hkT (fun r ↦ A.singularValues r) (V₀ x) i₀
    have horient : ∃ (U : EuclideanSpace ℝ (Fin T) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin T))
        (V : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)),
        η ≤ (V x_far) i₀ ∧ ∀ x : EuclideanSpace ℝ (Fin k),
          (U.symm (A x)) ⟨i₀, i₀.2.trans_le hkT⟩ = A.singularValues i₀ * (V x) i₀ := by
      by_cases hsign : 0 ≤ (V₀ x_far) i₀
      · exact ⟨U₀, V₀, by rwa [abs_of_nonneg hsign] at hi₀, hU₀A⟩
      · refine ⟨U₀.trans (LinearIsometryEquiv.neg ℝ), V₀.trans (LinearIsometryEquiv.neg ℝ),
          ?_, fun x ↦ ?_⟩
        · push Not at hsign; rw [abs_of_neg hsign] at hi₀; simpa using hi₀
        · change (U₀.symm (-(A x))) ⟨i₀, i₀.2.trans_le hkT⟩ =
            A.singularValues i₀ * (-(V₀ x)) i₀
          rw [map_neg, PiLp.neg_apply, PiLp.neg_apply, hU₀A x, mul_neg]
    obtain ⟨U, V, hVx_far, hUA⟩ := horient
    set j₀ : Fin T := ⟨i₀, i₀.2.trans_le hkT⟩
    set σ₀ : ℝ := A.singularValues i₀
    have hσ₀_pos : 0 < σ₀ := (mul_pos hscale ha).trans_le (hσ_lower i₀)
    set K' : Set (EuclideanSpace ℝ (Fin k)) := V '' K
    have hK'_comp : IsCompact K' := hK_comp.image V.continuous
    have hK'_ball : K' ⊆ closedBall 0 R₀ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [mem_closedBall_zero_iff, V.norm_map]; exact mem_closedBall_zero_iff.mp (hK_ball hx)
    let ψ : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T) :=
      fun w ↦ U.symm (ellipsoidToUnitBall hP hs w)
    have hψ_meas : Measurable ψ :=
      U.symm.continuous.measurable.comp (measurable_ellipsoidToUnitBall hP hs)
    have hψ_law : (volume[|quadSet P]).map ψ =
        TauCeti.Probability.uniformBallMeasure (0 : EuclideanSpace ℝ (Fin T)) 1 := by
      have hcomp : ψ = U.symm ∘ ellipsoidToUnitBall hP hs := rfl
      rw [hcomp, ← Measure.map_map U.symm.continuous.measurable
        (measurable_ellipsoidToUnitBall hP hs), map_ellipsoidToUnitBall_cond_quadSet hT hP hs]
      simpa using U.symm.map_uniformBallMeasure (0 : EuclideanSpace ℝ (Fin T)) 1
    have hcons_bound : ∀ (w : Fin T → ℝ),
        ∀ y ∈ V '' shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ),
          σ₀ * y i₀ ≤ 1 + (ψ w) j₀ := by
      rintro w _ ⟨x, hx, rfl⟩; rw [mem_shiftedParamSet_iff] at hx
      have hmem : (γHat ᵥ* Φ + w) - (x.ofLp + γHat) ᵥ* Φ ∈ quadSet P :=
        mem_consistentParams_iff.mp hx.2
      have heq_w : (γHat ᵥ* Φ + w) - (x.ofLp + γHat) ᵥ* Φ = w - x.ofLp ᵥ* Φ := by
        simp only [Matrix.add_vecMul]; abel
      rw [heq_w, mem_quadSet_iff_norm_ellipsoidToUnitBall_le_one hP hs,
        ellipsoidToUnitBall_sub hP hs w (x.ofLp ᵥ* Φ)] at hmem
      have hiso : ‖ψ w - U.symm (A x)‖ ≤ 1 := by simpa [ψ, A, ← map_sub, U.symm.norm_map] using hmem
      have hcoord : |(ψ w - U.symm (A x)) j₀| ≤ 1 :=
        (PiLp.norm_apply_le (ψ w - U.symm (A x)) j₀).trans hiso
      rw [PiLp.sub_apply, hUA x, abs_le] at hcoord; linarith
    have hdrop_of_cap : ∀ {w : Fin T → ℝ}, w ∈ openQuadSet P →
        (∀ y ∈ V '' shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ),
          y i₀ ≤ η / 2) →
        (η / 8) * r₀ ^ k ≤ meanWidth K -
          meanWidth (shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ)) := by
      intro w hw hcap
      have hw_quad : w ∈ quadSet P := openQuadSet_subset_quadSet P hw
      set K_w := shiftedParamSet γHat (Γ ∩ consistentParams P (γHat ᵥ* Φ + w) Φ)
      have h0_w : (0 : EuclideanSpace ℝ (Fin k)) ∈ V '' K_w :=
        ⟨0, zero_mem_shiftedParamSet ⟨hγHat, trueParam_mem_consistentParams hw_quad rfl⟩,
          map_zero V⟩
      rw [← meanWidth_image_linearIsometryEquiv V K, ← meanWidth_image_linearIsometryEquiv V K_w]
      exact meanWidth_drop_of_coord_cap hk hR₀ hη h0_w
        (image_mono (image_mono inter_subset_left)) hK'_comp hK'_ball i₀
        ⟨V x_far, ⟨x_far, hx_far_mem, rfl⟩, hVx_far⟩ hcap
    by_cases hcase : 4 / η ≤ σ₀
    · refine ⟨openQuadSet P, Subset.rfl, measurableSet_openQuadSet P, ?_, fun w hw ↦
        hdrop_of_cap hw fun y hy ↦ ?_⟩
      · have h1 : (volume[|quadSet P]) (openQuadSet P) = 1 := by
          rw [← cond_congr_ae (openQuadSet_ae_eq_quadSet hT hP hs),
            cond_apply (measurableSet_openQuadSet P), inter_self]
          exact ENNReal.inv_mul_cancel
            (by rw [measure_congr (openQuadSet_ae_eq_quadSet hT hP hs)]
                exact (volume_quadSet_pos hT hP hs).ne')
            ((measure_mono (openQuadSet_subset_quadSet P)).trans_lt (volume_quadSet_lt_top hP)).ne
        rw [h1, ENNReal.toReal_one]; exact pow_le_one₀ hτ_pos.le (by linarith)
      · have hnorm_lt : ‖ψ w‖ < 1 := by
          simpa [ψ, U.symm.norm_map] using
            (mem_openQuadSet_iff_norm_ellipsoidToUnitBall_lt_one hP hs).mp hw
        have hψ_lt : (ψ w) j₀ < 1 :=
          (le_abs_self _).trans_lt ((PiLp.norm_apply_le (ψ w) j₀).trans_lt hnorm_lt)
        have h1 : σ₀ * y i₀ < 2 := (hcons_bound w y hy).trans_lt (by linarith)
        by_cases hy0 : y i₀ ≤ 0
        · linarith
        · push Not at hy0
          have h2 := mul_le_mul_of_nonneg_right hcase hy0.le
          have h3 : (4 / η) * y i₀ < (4 / η) * (η / 2) := by
            have h4 : (4 / η) * (η / 2) = 2 := by field_simp; ring
            linarith
          exact (lt_of_mul_lt_mul_left h3 (by positivity)).le
    · set c_good : EuclideanSpace ℝ (Fin T) := (-1 + τ) • EuclideanSpace.single j₀ (1 : ℝ)
      set B_good : Set (EuclideanSpace ℝ (Fin T)) := ball c_good τ
      have hB_sub : B_good ⊆ ball (0 : EuclideanSpace ℝ (Fin T)) 1 := fun z hz ↦ by
        dsimp only [B_good] at hz; rw [mem_ball, dist_eq_norm] at hz; rw [mem_ball_zero_iff]
        have hnorm_c : ‖c_good‖ = 1 - τ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith : -1 + τ < 0)]
          have hs1 : ‖EuclideanSpace.single j₀ (1 : ℝ)‖ = 1 := by simp
          rw [hs1, mul_one]; ring
        calc ‖z‖ = ‖(z - c_good) + c_good‖ := by abel_nf
          _ ≤ ‖z - c_good‖ + ‖c_good‖ := norm_add_le _ _
          _ < τ + (1 - τ) := by linarith
          _ = 1 := by ring
      set E_good : Set (Fin T → ℝ) := ψ ⁻¹' B_good
      have hE_sub : E_good ⊆ openQuadSet P := fun w hw ↦ by
        rw [mem_openQuadSet_iff_norm_ellipsoidToUnitBall_lt_one hP hs]
        simpa [ψ, U.symm.norm_map] using mem_ball_zero_iff.mp (hB_sub hw)
      refine ⟨E_good, hE_sub, measurableSet_ball.preimage hψ_meas, ?_, fun w hw ↦
        hdrop_of_cap (hE_sub hw) fun y hy ↦ ?_⟩
      · have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
        have hVB0 : volume (ball (0 : EuclideanSpace ℝ (Fin T)) 1) ≠ 0 :=
          (measure_ball_pos volume _ zero_lt_one).ne'
        have hVBtop : volume (ball (0 : EuclideanSpace ℝ (Fin T)) 1) ≠ ⊤ := measure_ball_lt_top.ne
        have hprob_eq : (volume[|quadSet P]) E_good = ENNReal.ofReal (τ ^ T) := by
          rw [← Measure.map_apply hψ_meas measurableSet_ball, hψ_law,
            TauCeti.Probability.uniformBallMeasure_apply one_ne_zero, inter_eq_right.mpr hB_sub,
            Measure.addHaar_ball_of_pos volume _ hτ_pos, finrank_euclideanSpace_fin,
            ENNReal.mul_div_cancel_right hVB0 hVBtop]
        rw [hprob_eq, ENNReal.toReal_ofReal (pow_nonneg hτ_pos.le T)]
      · have hball : ‖ψ w - c_good‖ < τ := by
          dsimp only [E_good, B_good] at hw; rwa [mem_preimage, mem_ball, dist_eq_norm] at hw
        have hcoord : |(ψ w - c_good) j₀| < τ := (PiLp.norm_apply_le _ j₀).trans_lt hball
        have hψ_j₀ : (ψ w) j₀ < -1 + 2 * τ := by
          have hsub_j₀ : (ψ w - c_good) j₀ = (ψ w) j₀ - (-1 + τ) := by simp [c_good]
          rw [hsub_j₀] at hcoord; linarith [(abs_lt.mp hcoord).2]
        have h2τ : 2 * τ ≤ σ₀ * (η / 2) := by
          have h4τ : 4 * τ ≤ ellipsoidMinScale P * a * η := by
            have hmin := min_le_left (ellipsoidMinScale P * a * η) 1
            dsimp only [τ]; linarith
          linarith [mul_le_mul_of_nonneg_right (hσ_lower i₀) hη.le]
        exact (lt_of_mul_lt_mul_left (by linarith [hcons_bound w y hy] : σ₀ * y i₀ < σ₀ * (η / 2))
          hσ₀_pos.le).le

end MeanWidthAndSVD

end Papers.arxiv_2506_07622
