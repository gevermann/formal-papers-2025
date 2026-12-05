module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atefeh Gilani, Naima Tasnim, Lalitha
   Sankar, Oliver Kosut, "GeoClip: Geometry-Aware Clipping for Differentially Private SGD",
   arXiv:2506.06549 (v3), https://arxiv.org/abs/2506.06549. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Statistics.Whitening.Procedures
public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2506_06549.LowRankPCA
public import Papers.arxiv_2506_06549.MeasurableSpectrum
public import TauCeti.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# GeoClip Full-Covariance and Mini-Batch Algorithms

Formalization of the exponential moving average estimators, mini-batch covariance scaling,
eigenvalue clamping and trace-budget scaling absorption, Borel-measurable sorted
eigendecomposition wrapper, measurability of the single-step GeoClip transition, and single-sample
and mini-batch full-covariance GeoClip trajectories.

## Main declarations

- `Papers.arxiv_2506_06549.emaVecUpdate`, `Papers.arxiv_2506_06549.emaCovUpdate`,
  `Papers.arxiv_2506_06549.emaCovUpdate_one`, `Papers.arxiv_2506_06549.isSymm_emaCovUpdate`,
  `Papers.arxiv_2506_06549.posSemidef_emaCovUpdate`,
  `Papers.arxiv_2506_06549.posDef_emaCovUpdate`, and
  `Papers.arxiv_2506_06549.covMatrix_batchAverage`: running mean and covariance EMA updates,
  positive-(semi)definiteness preservation, and $1/|B|$ covariance scaling for i.i.d.
  mini-batch averages.
- `Papers.arxiv_2506_06549.clampEigenvalues`,
  `Papers.arxiv_2506_06549.sum_sqrt_clampEigenvalues_bounds`, and
  `Papers.arxiv_2506_06549.clampEigenvalues_scale_absorption`: eigenvalue clamping to
  $[h_1, h_2]$, trace-root bounds $d\sqrt{h_1} \le \sum_i \sqrt{\lambda_i} \le d\sqrt{h_2}$, and
  $\gamma$-scaling absorption into the upper clamping threshold $h_2$.
- `Papers.arxiv_2506_06549.fullTransform`, `Papers.arxiv_2506_06549.fullTransformInv`,
  `Papers.arxiv_2506_06549.fullTransform_mul_inv`,
  `Papers.arxiv_2506_06549.fullTransformInv_mul`,
  `Papers.arxiv_2506_06549.opNorm_fullTransform_le`,
  `Papers.arxiv_2506_06549.frobenius_fullTransform_le`,
  `Papers.arxiv_2506_06549.opNorm_fullTransformInv_le`, and
  `Papers.arxiv_2506_06549.frobenius_fullTransformInv_le`: full-dimensional clipping and
  inverse transforms with two-sided invertibility and operator/Frobenius norm bounds.
- `Papers.arxiv_2506_06549.canonicalEigenValues`,
  `Papers.arxiv_2506_06549.canonicalEigenVectors`,
  `Papers.arxiv_2506_06549.canonicalEigDecomp`,
  `Papers.arxiv_2506_06549.measurable_canonicalEigDecomp`,
  `Papers.arxiv_2506_06549.GeoClipFullState`,
  `Papers.arxiv_2506_06549.geoClipFullInit`, `Papers.arxiv_2506_06549.geoClipFullStep`,
  `Papers.arxiv_2506_06549.measurable_geoClipFullStep`,
  `Papers.arxiv_2506_06549.geoClipFullRun`, `Papers.arxiv_2506_06549.geoClipFullBatchStep`,
  and `Papers.arxiv_2506_06549.geoClipFullBatchRun`: Borel-measurable eigendecomposition,
  full-covariance GeoClip state transitions (single-sample and mini-batch size $B$), and
  trajectory invariants under standard Lean axioms.

## Source correspondence

- `arXiv:2506.06549v3`:
  - Section 3 (Algorithm 1, Eqs. (14)–(16)): full-covariance GeoClip algorithm, EMA
    updates, and mini-batch covariance scaling.
  - Section 4: trace-root bounds under eigenvalue clamping and $\gamma$-absorption into
    $h_2$.
-/

@[expose] public section

open scoped Matrix MatrixOrder

namespace Papers.arxiv_2506_06549

/-! ### 1. Matrix conjugation and Euclidean-action helpers -/

private lemma toEuclideanLin_mul_apply {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    A.toEuclideanLin (B.toEuclideanLin x) = (A * B).toEuclideanLin x := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  ext i; simp [Matrix.toEuclideanLin]

private lemma sum_sqrt_Icc_bounds {d : ℕ} [NeZero d] (lam : Fin d → ℝ) (h₁ h₂ : ℝ)
    (hh₁ : 0 < h₁) (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hhi : ∀ i : Fin d, lam i ≤ h₂) :
    0 < ∑ i : Fin d, Real.sqrt (lam i) ∧
      (d : ℝ) * Real.sqrt h₁ ≤ ∑ i : Fin d, Real.sqrt (lam i) ∧
      ∑ i : Fin d, Real.sqrt (lam i) ≤ (d : ℝ) * Real.sqrt h₂ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  refine ⟨Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (lt_of_lt_of_le hh₁ (hlo i))) hne, ?_, ?_⟩
  · calc (d : ℝ) * Real.sqrt h₁
      _ = ∑ _i : Fin d, Real.sqrt h₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, Real.sqrt (lam i) :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hlo i)
  · calc ∑ i : Fin d, Real.sqrt (lam i)
      _ ≤ ∑ _i : Fin d, Real.sqrt h₂ :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (hhi i)
      _ = (d : ℝ) * Real.sqrt h₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private noncomputable def coordCLM {d : ℕ} (r : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun z ↦ z r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  cont := (continuous_apply r).comp (PiLp.continuous_ofLp 2 _)

/-! ### 2. Exponential moving averages and mini-batch covariance scaling -/

/-- Exponential moving average update for the running gradient mean vector:
`emaVecUpdate β₁ a g_tilde = β₁ • a + (1 - β₁) • g_tilde`. -/
def emaVecUpdate {d : ℕ} (β₁ : ℝ) (a g_tilde : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := β₁ • a + (1 - β₁) • g_tilde

/-- Definitional expansion of `emaVecUpdate`. -/
theorem emaVecUpdate_def {d : ℕ} (β₁ : ℝ) (a g_tilde : EuclideanSpace ℝ (Fin d)) :
    emaVecUpdate β₁ a g_tilde = β₁ • a + (1 - β₁) • g_tilde := rfl

/-- Coordinatewise evaluation of `emaVecUpdate`. -/
@[simp, grind =]
theorem emaVecUpdate_apply {d : ℕ} (β₁ : ℝ) (a g_tilde : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    emaVecUpdate β₁ a g_tilde i = β₁ * a i + (1 - β₁) * g_tilde i := by simp [emaVecUpdate]

/-- Convex-combination norm preservation for `emaVecUpdate`: if `0 ≤ β₁ ≤ 1`, `‖a‖ ≤ R`, and
`‖g_tilde‖ ≤ R`, then `‖emaVecUpdate β₁ a g_tilde‖ ≤ R`. -/
theorem norm_emaVecUpdate_le {d : ℕ} {β₁ R : ℝ} (hβ₁_nonneg : 0 ≤ β₁) (hβ₁_le : β₁ ≤ 1)
    {a g_tilde : EuclideanSpace ℝ (Fin d)} (ha : ‖a‖ ≤ R) (hg : ‖g_tilde‖ ≤ R) :
    ‖emaVecUpdate β₁ a g_tilde‖ ≤ R := by
  rw [emaVecUpdate_def]
  calc ‖β₁ • a + (1 - β₁) • g_tilde‖
    _ ≤ ‖β₁ • a‖ + ‖(1 - β₁) • g_tilde‖ := norm_add_le _ _
    _ = β₁ * ‖a‖ + (1 - β₁) * ‖g_tilde‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hβ₁_nonneg,
        Real.norm_of_nonneg (sub_nonneg.mpr hβ₁_le)]
    _ ≤ β₁ * R + (1 - β₁) * R :=
      add_le_add (mul_le_mul_of_nonneg_left ha hβ₁_nonneg)
        (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hβ₁_le))
    _ = R := by ring

/-- Mini-batch exponential moving average update for the running gradient covariance matrix:
`emaCovUpdate β₂ B S z = β₂ • S + (B * (1 - β₂)) • vecMulVec z.ofLp z.ofLp`. -/
def emaCovUpdate {d : ℕ} (β₂ B : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  β₂ • S + (B * (1 - β₂)) • Matrix.vecMulVec z.ofLp z.ofLp

/-- Definitional expansion of `emaCovUpdate`. -/
theorem emaCovUpdate_def {d : ℕ} (β₂ B : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    emaCovUpdate β₂ B S z = β₂ • S + (B * (1 - β₂)) • Matrix.vecMulVec z.ofLp z.ofLp := rfl

/-- Entrywise evaluation of `emaCovUpdate`. -/
@[simp, grind =]
theorem emaCovUpdate_apply {d : ℕ} (β₂ B : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    emaCovUpdate β₂ B S z i j = β₂ * S i j + B * (1 - β₂) * (z i * z j) := by
  simp [emaCovUpdate, Matrix.vecMulVec_apply, mul_assoc]

/-- Single-sample specialization (`B = 1`) of `emaCovUpdate`. -/
@[simp, grind =]
theorem emaCovUpdate_one {d : ℕ} (β₂ : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    emaCovUpdate β₂ 1 S z = β₂ • S + (1 - β₂) • Matrix.vecMulVec z.ofLp z.ofLp := by
  simp [emaCovUpdate]

/-- Symmetry preservation under `emaCovUpdate`. -/
theorem isSymm_emaCovUpdate {d : ℕ} (β₂ B : ℝ) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.IsSymm)
    (z : EuclideanSpace ℝ (Fin d)) : (emaCovUpdate β₂ B S z).IsSymm := by
  rw [Matrix.IsSymm.ext_iff] at hS ⊢; intro i j; simp [hS i j, mul_comm]

/-- Positive-semidefiniteness preservation under `emaCovUpdate` for `0 ≤ β₂ ≤ 1` and `0 ≤ B`. -/
theorem posSemidef_emaCovUpdate {d : ℕ} {β₂ B : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hβ₂_nonneg : 0 ≤ β₂) (hβ₂_le : β₂ ≤ 1) (hB : 0 ≤ B) (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ (Fin d)) : (emaCovUpdate β₂ B S z).PosSemidef := by
  have hzz : (Matrix.vecMulVec z.ofLp z.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star z.ofLp
  exact (hS.smul hβ₂_nonneg).add (hzz.smul (mul_nonneg hB (sub_nonneg.mpr hβ₂_le)))

/-- Positive-definiteness preservation under `emaCovUpdate` for `0 < β₂ ≤ 1` and `0 ≤ B`. -/
theorem posDef_emaCovUpdate {d : ℕ} {β₂ B : ℝ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hβ₂_pos : 0 < β₂) (hβ₂_le : β₂ ≤ 1) (hB : 0 ≤ B) (hS : S.PosDef)
    (z : EuclideanSpace ℝ (Fin d)) : (emaCovUpdate β₂ B S z).PosDef := by
  have hzz : (Matrix.vecMulVec z.ofLp z.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star z.ofLp
  exact (hS.smul hβ₂_pos).add_posSemidef (hzz.smul (mul_nonneg hB (sub_nonneg.mpr hβ₂_le)))

/-- Covariance matrix scaling for the average of `B` i.i.d. square-integrable random vectors:
`covMatrix(B⁻¹ • ∑ i, X_i) = B⁻¹ • covMatrix(X_0)`. -/
theorem covMatrix_batchAverage {d B : ℕ} [NeZero B] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {X : Fin B → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ i, MeasureTheory.MemLp (X i) 2 P)
    (hindep : Pairwise (fun i j ↦ ProbabilityTheory.IndepFun (X i) (X j) P))
    (hident : ∀ i, ProbabilityTheory.IdentDistrib (X i) (X 0) P P) :
    TauCeti.covMatrix (P.map (fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, X i ω)) =
      (B : ℝ)⁻¹ • TauCeti.covMatrix (P.map (X 0)) := by
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  have hcoord : ∀ (r : Fin d) (i : Fin B), MeasureTheory.MemLp (fun ω ↦ X i ω r) 2 P :=
    fun r i ↦ (coordCLM r).comp_memLp' (hX i)
  have hY_aem : AEMeasurable (fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, X i ω) P :=
    ((Finset.aestronglyMeasurable_fun_sum Finset.univ
      fun i _ ↦ (hX i).aestronglyMeasurable).const_smul (B : ℝ)⁻¹).aemeasurable
  ext r c
  rw [TauCeti.covMatrix_apply, Matrix.smul_apply, TauCeti.covMatrix_apply, smul_eq_mul]
  change ProbabilityTheory.covariance (coordCLM r) (coordCLM c)
      (P.map (fun ω ↦ (B : ℝ)⁻¹ • ∑ i : Fin B, X i ω)) =
    (B : ℝ)⁻¹ * ProbabilityTheory.covariance (coordCLM r) (coordCLM c) (P.map (X 0))
  rw [ProbabilityTheory.covariance_map_fun (coordCLM r).continuous.aestronglyMeasurable
    (coordCLM c).continuous.aestronglyMeasurable hY_aem]
  have hlin : ∀ q : Fin d, (fun ω ↦ coordCLM q ((B : ℝ)⁻¹ • ∑ i : Fin B, X i ω)) =
      fun ω ↦ (B : ℝ)⁻¹ * ∑ i : Fin B, X i ω q := fun q ↦ by
    ext ω; rw [map_smul, map_sum, smul_eq_mul]; rfl
  rw [hlin r, hlin c, ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right,
    ProbabilityTheory.covariance_fun_sum_fun_sum (hcoord r) (hcoord c)]
  have hdiag : ∀ i : Fin B,
      (∑ j : Fin B, ProbabilityTheory.covariance (fun ω ↦ X i ω r) (fun ω ↦ X j ω c) P) =
        ProbabilityTheory.covariance (coordCLM r) (coordCLM c) (P.map (X 0)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · change ProbabilityTheory.covariance (fun ω ↦ coordCLM r (X i ω))
        (fun ω ↦ coordCLM c (X i ω)) P = _
      rw [← ProbabilityTheory.covariance_map_fun (X := coordCLM r) (Y := coordCLM c) (Z := X i)
        (coordCLM r).continuous.aestronglyMeasurable
        (coordCLM c).continuous.aestronglyMeasurable
        (hX i).aestronglyMeasurable.aemeasurable, (hident i).map_eq]
    · intro j _ hji
      exact ((hindep hji.symm).comp (coordCLM r).continuous.measurable
        (coordCLM c).continuous.measurable).covariance_eq_zero (hcoord r i) (hcoord c j)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hB_ne]

/-! ### 3. Eigenvalue clamping and scaling absorption -/

/-- Elementwise clamping of an eigenvalue vector `lam` to the interval `[h₁, h₂]`:
`clampEigenvalues h₁ h₂ lam i = max h₁ (min h₂ (lam i))`. -/
def clampEigenvalues {k : ℕ} (h₁ h₂ : ℝ) (lam : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ max h₁ (min h₂ (lam i))

/-- Definitional expansion of `clampEigenvalues`. -/
theorem clampEigenvalues_def {k : ℕ} (h₁ h₂ : ℝ) (lam : Fin k → ℝ) :
    clampEigenvalues h₁ h₂ lam = fun i ↦ max h₁ (min h₂ (lam i)) := rfl

/-- Coordinatewise evaluation of `clampEigenvalues`. -/
@[simp, grind =]
theorem clampEigenvalues_apply {k : ℕ} (h₁ h₂ : ℝ) (lam : Fin k → ℝ) (i : Fin k) :
    clampEigenvalues h₁ h₂ lam i = max h₁ (min h₂ (lam i)) := rfl

/-- Lower bound `h₁ ≤ clampEigenvalues h₁ h₂ lam i`. -/
theorem le_clampEigenvalues {k : ℕ} (h₁ h₂ : ℝ) (lam : Fin k → ℝ) (i : Fin k) :
    h₁ ≤ clampEigenvalues h₁ h₂ lam i := le_max_left h₁ _

/-- Upper bound `clampEigenvalues h₁ h₂ lam i ≤ h₂` when `h₁ ≤ h₂`. -/
theorem clampEigenvalues_le {k : ℕ} {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂) (lam : Fin k → ℝ) (i : Fin k) :
    clampEigenvalues h₁ h₂ lam i ≤ h₂ := max_le h12 (min_le_left h₂ _)

/-- Strict positivity of clamped eigenvalues when `0 < h₁ ≤ h₂`. -/
theorem clampEigenvalues_pos {k : ℕ} {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (lam : Fin k → ℝ) (i : Fin k) : 0 < clampEigenvalues h₁ h₂ lam i := by
  by_cases h : lam i ≤ h₂
  · exact lt_of_lt_of_le hh₁ (le_max_left h₁ _)
  · exact lt_of_lt_of_le (lt_of_lt_of_le hh₁ h12)
      ((le_min le_rfl (le_of_not_ge h)).trans (le_max_right h₁ _))

/-- Clamping preserves antitonicity of an ordered eigenvalue vector. -/
theorem antitone_clampEigenvalues {k : ℕ} (h₁ h₂ : ℝ) {lam : Fin k → ℝ} (hlam : Antitone lam) :
    Antitone (clampEigenvalues h₁ h₂ lam) :=
  fun _ _ hij ↦ max_le_max_left h₁ (min_le_min_left h₂ (hlam hij))

/-- Two-sided trace-root bounds `d * √h₁ ≤ ∑ i, √(clampEigenvalues h₁ h₂ lam i) ≤ d * √h₂`
for `h₁ ≤ h₂`. -/
theorem sum_sqrt_clampEigenvalues_bounds {d : ℕ} {h₁ h₂ : ℝ} (h12 : h₁ ≤ h₂)
    (lam : Fin d → ℝ) :
    (d : ℝ) * Real.sqrt h₁ ≤ ∑ i : Fin d, Real.sqrt (clampEigenvalues h₁ h₂ lam i) ∧
      ∑ i : Fin d, Real.sqrt (clampEigenvalues h₁ h₂ lam i) ≤ (d : ℝ) * Real.sqrt h₂ := by
  refine ⟨?_, ?_⟩
  · calc (d : ℝ) * Real.sqrt h₁
      _ = ∑ _i : Fin d, Real.sqrt h₁ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin d, Real.sqrt (clampEigenvalues h₁ h₂ lam i) :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (le_clampEigenvalues h₁ h₂ lam i)
  · calc ∑ i : Fin d, Real.sqrt (clampEigenvalues h₁ h₂ lam i)
      _ ≤ ∑ _i : Fin d, Real.sqrt h₂ :=
        Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (clampEigenvalues_le h12 lam i)
      _ = (d : ℝ) * Real.sqrt h₂ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Positive scaling commutes with `clampEigenvalues`. -/
theorem clampEigenvalues_scale {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (h₁ h₂ : ℝ) (lam : Fin k → ℝ)
    (i : Fin k) :
    clampEigenvalues (c * h₁) (c * h₂) (fun j ↦ c * lam j) i =
      c * clampEigenvalues h₁ h₂ lam i := by
  simp only [clampEigenvalues_apply, mul_min_of_nonneg _ _ hc, mul_max_of_nonneg _ _ hc]

/-- Scaling absorption identity: rescaling the eigenvalues and clamping thresholds `[h₁, h₂]` by
`γ⁻¹` (for `γ > 0`) under trace budget `1` yields the exact same transformation matrix as clamping
in `[h₁, h₂]` under trace budget `γ`. -/
theorem clampEigenvalues_scale_absorption {d : ℕ} {γ h₁ h₂ : ℝ}
    (hγ : 0 < γ) (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    Real.sqrt (1 / ∑ i : Fin d, Real.sqrt
        (clampEigenvalues (γ⁻¹ * h₁) (γ⁻¹ * h₂) (fun i ↦ γ⁻¹ * lam i) i)) •
      (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt
        (clampEigenvalues (γ⁻¹ * h₁) (γ⁻¹ * h₂) (fun i ↦ γ⁻¹ * lam i) i)))⁻¹) * Uᵀ) =
    Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (clampEigenvalues h₁ h₂ lam i)) •
      (Matrix.diagonal
        (fun i ↦ (Real.sqrt (Real.sqrt (clampEigenvalues h₁ h₂ lam i)))⁻¹) * Uᵀ) := by
  by_cases hd : d = 0
  · subst hd; ext i j; exact Fin.elim0 i
  · have hne : NeZero d := ⟨hd⟩
    let c : Fin d → ℝ := clampEigenvalues h₁ h₂ lam
    have hγ_inv : 0 ≤ γ⁻¹ := inv_nonneg.mpr hγ.le
    have hscale : ∀ i, clampEigenvalues (γ⁻¹ * h₁) (γ⁻¹ * h₂) (fun j ↦ γ⁻¹ * lam j) i =
        γ⁻¹ * c i := fun i ↦ clampEigenvalues_scale hγ_inv h₁ h₂ lam i
    let S : ℝ := ∑ i : Fin d, Real.sqrt (c i)
    have hS_pos : 0 < S := (sum_sqrt_Icc_bounds c h₁ h₂ hh₁
      (le_clampEigenvalues h₁ h₂ lam) (clampEigenvalues_le h12 lam)).1
    have hsum_eq : ∑ i : Fin d, Real.sqrt
        (clampEigenvalues (γ⁻¹ * h₁) (γ⁻¹ * h₂) (fun j ↦ γ⁻¹ * lam j) i) =
        (Real.sqrt γ)⁻¹ * S := by
      simp_rw [hscale, Real.sqrt_mul hγ_inv, Real.sqrt_inv, ← Finset.mul_sum]; rfl
    have hdiv_eq : 1 / ((Real.sqrt γ)⁻¹ * S) = Real.sqrt γ / S := by
      field_simp [(Real.sqrt_pos.mpr hγ).ne', hS_pos.ne']
    ext r col
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      smul_eq_mul, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum_eq, hdiv_eq, Real.sqrt_div (Real.sqrt_nonneg γ), Real.sqrt_div hγ.le S, hscale r,
      Real.sqrt_mul hγ_inv, Real.sqrt_inv, Real.sqrt_mul (inv_nonneg.mpr (Real.sqrt_nonneg γ)),
      Real.sqrt_inv, mul_inv, inv_inv]
    calc (Real.sqrt (Real.sqrt γ) / Real.sqrt S) *
          (Real.sqrt (Real.sqrt γ) * (Real.sqrt (Real.sqrt (c r)))⁻¹ * U col r)
      _ = ((Real.sqrt (Real.sqrt γ) * Real.sqrt (Real.sqrt γ)) / Real.sqrt S) *
            ((Real.sqrt (Real.sqrt (c r)))⁻¹ * U col r) := by ring
      _ = (Real.sqrt γ / Real.sqrt S) * ((Real.sqrt (Real.sqrt (c r)))⁻¹ * U col r) := by
        rw [Real.mul_self_sqrt (Real.sqrt_nonneg γ)]

/-! ### 4. Full-dimensional geometry-aware clipping transforms -/

/-- Full-dimensional geometry-aware clipping transformation matrix
`M = (γ / ∑ i, √(lam i))^{1/2} * diag((√√(lam i))⁻¹) * Uᵀ`. -/
noncomputable def fullTransform {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lowRankTransform γ lam U

/-- Definitional expansion of `fullTransform`. -/
theorem fullTransform_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    fullTransform γ lam U =
      Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)) •
        (Matrix.diagonal (fun i ↦ (Real.sqrt (Real.sqrt (lam i)))⁻¹) * Uᵀ) := rfl

/-- Entrywise evaluation of `fullTransform`. -/
@[simp, grind =]
theorem fullTransform_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    fullTransform γ lam U i j =
      Real.sqrt (γ / ∑ k : Fin d, Real.sqrt (lam k)) *
        ((Real.sqrt (Real.sqrt (lam i)))⁻¹ * U j i) :=
  lowRankTransform_apply γ lam U i j

/-- Explicit inverse `M⁻¹ = (γ / ∑ i, √(lam i))^{-1/2} * U * diag(√√(lam i))` of
`fullTransform`. -/
noncomputable def fullTransformInv {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  lowRankTransformInv γ lam U

/-- Definitional expansion of `fullTransformInv`. -/
theorem fullTransformInv_def {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ) (U : Matrix (Fin d) (Fin d) ℝ) :
    fullTransformInv γ lam U =
      (Real.sqrt (γ / ∑ i : Fin d, Real.sqrt (lam i)))⁻¹ •
        (U * Matrix.diagonal (fun i ↦ Real.sqrt (Real.sqrt (lam i)))) := rfl

/-- Entrywise evaluation of `fullTransformInv`. -/
@[simp, grind =]
theorem fullTransformInv_apply {d : ℕ} (γ : ℝ) (lam : Fin d → ℝ)
    (U : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    fullTransformInv γ lam U i j =
      (Real.sqrt (γ / ∑ k : Fin d, Real.sqrt (lam k)))⁻¹ *
        (U i j * Real.sqrt (Real.sqrt (lam j))) :=
  lowRankTransformInv_apply γ lam U i j

private lemma orth_to_isOrthonormalCols {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : U.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr ((Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hU)

/-- Right-inverse identity `fullTransform γ lam U * fullTransformInv γ lam U = 1`. -/
theorem fullTransform_mul_inv {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    fullTransform γ lam U * fullTransformInv γ lam U = 1 :=
  lowRankTransform_mul_inv (orth_to_isOrthonormalCols hU) hlam hγ

/-- Left-inverse identity `fullTransformInv γ lam U * fullTransform γ lam U = 1`. -/
theorem fullTransformInv_mul {d : ℕ} {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hlam : ∀ i : Fin d, 0 < lam i) (hγ : 0 < γ) :
    fullTransformInv γ lam U * fullTransform γ lam U = 1 := by
  rw [fullTransformInv, fullTransform, lowRankTransformInv_mul_eq U hlam hγ]
  exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hU

/-- Operator-norm bound on `fullTransform` when eigenvalues are bounded below by `h₁ > 0`. -/
theorem opNorm_fullTransform_le {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ h₁ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh₁ : 0 < h₁)
    (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hγ : 0 < γ) :
    ‖(fullTransform γ lam U).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (γ / ((d : ℝ) * h₁)) :=
  opNorm_lowRankTransform_le (orth_to_isOrthonormalCols hU) hh₁ hlo hγ

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm bound on `fullTransform` when eigenvalues are bounded below by `h₁ > 0`. -/
theorem frobenius_fullTransform_le {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ h₁ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh₁ : 0 < h₁)
    (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hγ : 0 < γ) :
    ‖fullTransform γ lam U‖ ≤ Real.sqrt (γ / h₁) :=
  frobenius_lowRankTransform_le (orth_to_isOrthonormalCols hU) hh₁ hlo hγ

/-- Operator-norm bound on `fullTransformInv` when eigenvalues lie in `[h₁, h₂]` (`0 < h₁ ≤ h₂`). -/
theorem opNorm_fullTransformInv_le {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ h₁ h₂ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hhi : ∀ i : Fin d, lam i ≤ h₂) (hγ : 0 < γ) :
    ‖(fullTransformInv γ lam U).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt ((d : ℝ) * h₂ / γ) :=
  opNorm_lowRankTransformInv_le (orth_to_isOrthonormalCols hU) hh₁ h12 hlo hhi hγ

open scoped Matrix.Norms.Frobenius in
/-- Frobenius-norm bound on `fullTransformInv` when eigenvalues lie in `[h₁, h₂]`
(`0 < h₁ ≤ h₂`). -/
theorem frobenius_fullTransformInv_le {d : ℕ} [NeZero d] {lam : Fin d → ℝ}
    {U : Matrix (Fin d) (Fin d) ℝ} {γ h₁ h₂ : ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂)
    (hlo : ∀ i : Fin d, h₁ ≤ lam i) (hhi : ∀ i : Fin d, lam i ≤ h₂) (hγ : 0 < γ) :
    ‖fullTransformInv γ lam U‖ ≤ (d : ℝ) * Real.sqrt (h₂ / γ) :=
  frobenius_lowRankTransformInv_le (orth_to_isOrthonormalCols hU) hh₁ h12 hlo hhi hγ

/-! ### 5. Full-covariance GeoClip step and trajectory -/

/-- Canonical Borel-measurable sorted eigenvalues for a `d × d` real matrix (via `symmPart`). -/
noncomputable def canonicalEigenValues {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : Fin d → ℝ :=
  measurableSortedEigenValues S

/-- Canonical Borel-measurable orthogonal eigenvector matrix for a `d × d` real matrix (via
`symmPart`). -/
noncomputable def canonicalEigenVectors {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  measurableSortedEigenVectors S

/-- The canonical eigenvalues and eigenvectors form a sorted orthogonal eigendecomposition
`S = U * diag(lam) * Uᵀ` with `Antitone lam` for any Hermitian matrix `S`. -/
theorem isSortedEigenDecomp_canonical {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.IsHermitian) :
    Matrix.IsSortedEigenDecomp S (canonicalEigenValues S) (canonicalEigenVectors S) :=
  isSortedEigenDecomp_measurableSortedEigen_of_isHermitian hS

/-- Symmetric part `(1 / 2) • (S + Sᵀ)` of a square real matrix. -/
noncomputable def symmPartAux {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  symmPart S

/-- The symmetric part `symmPartAux S` is always Hermitian. -/
theorem isHermitian_symmPartAux {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (symmPartAux S).IsHermitian :=
  isHermitian_symmPart S

/-- Canonical Borel-measurable sorted eigendecomposition of `S` (via `symmPart S`). -/
noncomputable def canonicalEigDecomp {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ :=
  (measurableSortedEigenValues S, measurableSortedEigenVectors S)

/-- The eigenvector matrix returned by `canonicalEigDecomp` is always orthogonal. -/
theorem canonicalEigDecomp_orth {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    (canonicalEigDecomp S).2 ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  (isSortedEigenDecomp_measurableSortedEigen S).1

/-- The canonical sorted eigendecomposition map `S ↦ canonicalEigDecomp S` is Borel
measurable. -/
theorem measurable_canonicalEigDecomp {d : ℕ} : Measurable (canonicalEigDecomp (d := d)) :=
  measurable_measurableSortedEigenValues.prodMk measurable_measurableSortedEigenVectors

/-- State of full-covariance GeoClip at iteration `t`. -/
@[ext]
structure GeoClipFullState (d : ℕ) where
  /-- Current model parameter vector in `ℝ^d`. -/
  θ : EuclideanSpace ℝ (Fin d)
  /-- Running exponential moving average of privatized gradients in `ℝ^d`. -/
  a : EuclideanSpace ℝ (Fin d)
  /-- Running exponential moving average of the gradient covariance matrix in `ℝ^{d × d}`. -/
  S : Matrix (Fin d) (Fin d) ℝ
  /-- Forward geometry-aware clipping transformation matrix in `ℝ^{d × d}`. -/
  M : Matrix (Fin d) (Fin d) ℝ
  /-- Inverse geometry-aware back-projection transformation matrix in `ℝ^{d × d}`. -/
  M_inv : Matrix (Fin d) (Fin d) ℝ

/-- Initial state `geoClipFullInit θ₀` of full-covariance GeoClip with `a₀ = 0`, `S₀ = I_d`, and
`M₀ = M₀^{inv} = I_d`. -/
@[simps]
def geoClipFullInit {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) : GeoClipFullState d :=
  ⟨θ₀, 0, 1, 1, 1⟩

/-- Definitional expansion of `geoClipFullInit`. -/
theorem geoClipFullInit_def {d : ℕ} (θ₀ : EuclideanSpace ℝ (Fin d)) :
    geoClipFullInit θ₀ = ⟨θ₀, 0, 1, 1, 1⟩ := rfl

/-- Single iteration step of full-covariance GeoClip given stochastic gradient `g` and injected
noise vector `noise`. -/
@[simps]
noncomputable def geoClipFullStep {d : ℕ} (η h₁ h₂ β₁ β₂ γ : ℝ)
    (st : GeoClipFullState d) (g noise : EuclideanSpace ℝ (Fin d)) : GeoClipFullState d :=
  let ω := st.M.toEuclideanLin (g - st.a)
  let g_tilde := st.M_inv.toEuclideanLin ((max 1 ‖ω‖)⁻¹ • ω + noise) + st.a
  let S_next := emaCovUpdate β₂ 1 st.S (g_tilde - st.a)
  let eig := canonicalEigDecomp S_next
  let lam_clamped := clampEigenvalues h₁ h₂ eig.1
  ⟨st.θ - η • g_tilde, emaVecUpdate β₁ st.a g_tilde, S_next,
   fullTransform γ lam_clamped eig.2, fullTransformInv γ lam_clamped eig.2⟩

/-- Definitional expansion of `geoClipFullStep`. -/
theorem geoClipFullStep_def {d : ℕ} (η h₁ h₂ β₁ β₂ γ : ℝ)
    (st : GeoClipFullState d) (g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipFullStep η h₁ h₂ β₁ β₂ γ st g noise =
      let ω := st.M.toEuclideanLin (g - st.a)
      let ω_bar := (max 1 ‖ω‖)⁻¹ • ω
      let ω_tilde := ω_bar + noise
      let g_tilde := st.M_inv.toEuclideanLin ω_tilde + st.a
      let eig := canonicalEigDecomp (emaCovUpdate β₂ 1 st.S (g_tilde - st.a))
      let lam_clamped := clampEigenvalues h₁ h₂ eig.1
      ⟨st.θ - η • g_tilde, emaVecUpdate β₁ st.a g_tilde,
       emaCovUpdate β₂ 1 st.S (g_tilde - st.a),
       fullTransform γ lam_clamped eig.2, fullTransformInv γ lam_clamped eig.2⟩ := rfl

/-- Full-covariance GeoClip trajectory `t ↦ st_t` driven by per-sample gradient oracle `gradF`,
sample index schedule `idx`, and noise sequence `noise`. -/
noncomputable def geoClipFullRun {d : ℕ} {ι : Type*}
    (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η h₁ h₂ β₁ β₂ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (idx : ℕ → ι) (noise : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → GeoClipFullState d
  | 0 => geoClipFullInit θ₀
  | t + 1 =>
      let st := geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t
      geoClipFullStep η h₁ h₂ β₁ β₂ γ st (gradF (idx t) st.θ) (noise t)

section FullRun

variable {d : ℕ} {ι : Type*}
  (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (η h₁ h₂ β₁ β₂ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
  (idx : ℕ → ι) (noise : ℕ → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem geoClipFullRun_zero :
    geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise 0 = geoClipFullInit θ₀ := rfl

@[simp, grind =]
theorem geoClipFullRun_succ (t : ℕ) :
    geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise (t + 1) =
      let st := geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t
      geoClipFullStep η h₁ h₂ β₁ β₂ γ st (gradF (idx t) st.θ) (noise t) := rfl

/-- Along `geoClipFullRun`, the running covariance estimate `S_t` is positive definite for all `t`
whenever `0 < β₂ ≤ 1`. -/
theorem geoClipFullRun_posDef_S (hβ₂_pos : 0 < β₂) (hβ₂_le : β₂ ≤ 1) (t : ℕ) :
    (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).S.PosDef := by
  induction t with
  | zero => rw [geoClipFullRun_zero, geoClipFullInit_S]; exact Matrix.PosDef.one
  | succ t ih =>
    rw [geoClipFullRun_succ, geoClipFullStep_S]
    exact posDef_emaCovUpdate hβ₂_pos hβ₂_le zero_le_one ih _

/-- Along `geoClipFullRun`, `M_t * M_inv_t = 1` for all `t`. -/
theorem geoClipFullRun_mul_inv [NeZero d] (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M *
      (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M_inv = 1 := by
  rcases t with _ | t
  · simp
  · rw [geoClipFullRun_succ, geoClipFullStep_M, geoClipFullStep_M_inv]
    exact fullTransform_mul_inv (canonicalEigDecomp_orth _) (clampEigenvalues_pos hh₁ h12 _) hγ

/-- Along `geoClipFullRun`, `M_inv_t * M_t = 1` for all `t`. -/
theorem geoClipFullRun_inv_mul (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M_inv *
      (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M = 1 := by
  rcases t with _ | t
  · simp
  · rw [geoClipFullRun_succ, geoClipFullStep_M, geoClipFullStep_M_inv]
    exact fullTransformInv_mul (canonicalEigDecomp_orth _) (clampEigenvalues_pos hh₁ h12 _) hγ

/-- Along `geoClipFullRun`, `M_t` is invertible (`IsUnit M_t`) for all `t`. -/
theorem geoClipFullRun_isUnit_M [NeZero d] (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    IsUnit (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M :=
  (⟨_, _, geoClipFullRun_mul_inv gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise hh₁ h12 hγ t,
    geoClipFullRun_inv_mul gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise hh₁ h12 hγ t⟩ :
      Units (Matrix (Fin d) (Fin d) ℝ)).isUnit

/-- Along `geoClipFullRun`, `M_inv_t = M_t⁻¹` for all `t`. -/
theorem geoClipFullRun_M_inv_eq_inv [NeZero d]
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M_inv =
      (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M⁻¹ :=
  (Matrix.inv_eq_right_inv
    (geoClipFullRun_mul_inv gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise hh₁ h12 hγ t)).symm

private lemma one_toEuclideanCLM {d : ℕ} :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
  ext x i; simp [Matrix.toEuclideanLin]

/-- At `t = 0`, `M_0` has operator norm equal to `1` for `d ≥ 1`. -/
theorem geoClipFullRun_zero_opNorm_M [NeZero d] :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      0).M.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  rw [geoClipFullRun_zero, geoClipFullInit_M, one_toEuclideanCLM, ContinuousLinearMap.norm_id]

/-- At `t = 0`, `M_inv_0` has operator norm equal to `1` for `d ≥ 1`. -/
theorem geoClipFullRun_zero_opNorm_M_inv [NeZero d] :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      0).M_inv.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  rw [geoClipFullRun_zero, geoClipFullInit_M_inv, one_toEuclideanCLM, ContinuousLinearMap.norm_id]

open scoped Matrix.Norms.Frobenius in
/-- At `t = 0`, `M_0` and `M_inv_0` have Frobenius norm `√d`. -/
theorem geoClipFullRun_zero_frobenius_M :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise 0).M‖ = Real.sqrt d ∧
      ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise 0).M_inv‖ = Real.sqrt d := by
  have h1 : ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ = Real.sqrt d := by
    simpa [Fintype.card_fin] using
      congrArg NNReal.toReal (Matrix.frobenius_nnNorm_one (n := Fin d) (α := ℝ))
  rw [geoClipFullRun_zero, geoClipFullInit_M, geoClipFullInit_M_inv]; exact ⟨h1, h1⟩

/-- Uniform operator-norm bound on `M_t` for all `t ≥ 1`: `‖M_t‖_op ≤ √(γ / (d * h₁))`. -/
theorem geoClipFullRun_opNorm_M_le_of_pos [NeZero d]
    (hh₁ : 0 < h₁) (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      t).M.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt (γ / ((d : ℝ) * h₁)) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact opNorm_fullTransform_le (canonicalEigDecomp_orth _) hh₁
    (le_clampEigenvalues h₁ h₂ _) hγ

open scoped Matrix.Norms.Frobenius in
/-- Uniform Frobenius-norm bound on `M_t` for all `t ≥ 1`: `‖M_t‖_F ≤ √(γ / h₁)`. -/
theorem geoClipFullRun_frobenius_M_le_of_pos [NeZero d]
    (hh₁ : 0 < h₁) (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M‖ ≤ Real.sqrt (γ / h₁) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact frobenius_fullTransform_le (canonicalEigDecomp_orth _) hh₁
    (le_clampEigenvalues h₁ h₂ _) hγ

/-- Uniform operator-norm bound on `M_inv_t` for all `t ≥ 1`:
`‖M_inv_t‖_op ≤ √(d * h₂ / γ)`. -/
theorem geoClipFullRun_opNorm_M_inv_le_of_pos [NeZero d]
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      t).M_inv.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt ((d : ℝ) * h₂ / γ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact opNorm_fullTransformInv_le (canonicalEigDecomp_orth _) hh₁ h12
    (le_clampEigenvalues h₁ h₂ _) (clampEigenvalues_le h12 _) hγ

open scoped Matrix.Norms.Frobenius in
/-- Uniform Frobenius-norm bound on `M_inv_t` for all `t ≥ 1`: `‖M_inv_t‖_F ≤ d * √(h₂ / γ)`. -/
theorem geoClipFullRun_frobenius_M_inv_le_of_pos [NeZero d]
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) {t : ℕ} (ht : 1 ≤ t) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M_inv‖ ≤
      (d : ℝ) * Real.sqrt (h₂ / γ) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact frobenius_fullTransformInv_le (canonicalEigDecomp_orth _) hh₁ h12
    (le_clampEigenvalues h₁ h₂ _) (clampEigenvalues_le h12 _) hγ

/-- Uniform operator-norm bound on `M_t` across all `t : ℕ` (including `t = 0`). -/
theorem geoClipFullRun_opNorm_M_le [NeZero d]
    (hh₁ : 0 < h₁) (hγ : 0 < γ) (t : ℕ) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      t).M.toEuclideanLin.toContinuousLinearMap‖ ≤ max 1 (Real.sqrt (γ / ((d : ℝ) * h₁))) := by
  rcases t with _ | t
  · rw [geoClipFullRun_zero_opNorm_M]; exact le_max_left _ _
  · exact (geoClipFullRun_opNorm_M_le_of_pos gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      hh₁ hγ (Nat.succ_pos t)).trans (le_max_right _ _)

open scoped Matrix.Norms.Frobenius in
/-- Uniform Frobenius-norm bound on `M_t` across all `t : ℕ` (including `t = 0`). -/
theorem geoClipFullRun_frobenius_M_le [NeZero d]
    (hh₁ : 0 < h₁) (hγ : 0 < γ) (t : ℕ) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M‖ ≤
      max (Real.sqrt d) (Real.sqrt (γ / h₁)) := by
  rcases t with _ | t
  · rw [(geoClipFullRun_zero_frobenius_M gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise).1]
    exact le_max_left _ _
  · exact (geoClipFullRun_frobenius_M_le_of_pos gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      hh₁ hγ (Nat.succ_pos t)).trans (le_max_right _ _)

/-- Uniform operator-norm bound on `M_inv_t` across all `t : ℕ` (including `t = 0`). -/
theorem geoClipFullRun_opNorm_M_inv_le [NeZero d]
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      t).M_inv.toEuclideanLin.toContinuousLinearMap‖ ≤ max 1 (Real.sqrt ((d : ℝ) * h₂ / γ)) := by
  rcases t with _ | t
  · rw [geoClipFullRun_zero_opNorm_M_inv]; exact le_max_left _ _
  · exact (geoClipFullRun_opNorm_M_inv_le_of_pos gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      hh₁ h12 hγ (Nat.succ_pos t)).trans (le_max_right _ _)

open scoped Matrix.Norms.Frobenius in
/-- Uniform Frobenius-norm bound on `M_inv_t` across all `t : ℕ` (including `t = 0`). -/
theorem geoClipFullRun_frobenius_M_inv_le [NeZero d]
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ) (t : ℕ) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).M_inv‖ ≤
      max (Real.sqrt d) ((d : ℝ) * Real.sqrt (h₂ / γ)) := by
  rcases t with _ | t
  · rw [(geoClipFullRun_zero_frobenius_M gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise).2]
    exact le_max_left _ _
  · exact (geoClipFullRun_frobenius_M_inv_le_of_pos gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
      hh₁ h12 hγ (Nat.succ_pos t)).trans (le_max_right _ _)

/-- General norm bound on the running mean `a_t` along `geoClipFullRun` in terms of the gradient
bound `G` and cumulative back-projected noise. -/
theorem geoClipFullRun_norm_a_le (G : ℝ)
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ)
    (hβ₁_nonneg : 0 ≤ β₁) (hβ₁_le : β₁ ≤ 1)
    (hG : 0 ≤ G) (hgradF : ∀ k θ, ‖gradF k θ‖ ≤ G) (t : ℕ) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).a‖ ≤
      G + (1 - β₁) * ∑ s ∈ Finset.range t,
        ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise s).M_inv.toEuclideanLin (noise s)‖ := by
  induction t with
  | zero => simp [hG]
  | succ t ih =>
    let st := geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t
    let g := gradF (idx t) st.θ
    let ω := st.M.toEuclideanLin (g - st.a)
    let c := max 1 ‖ω‖
    have hc_inv_nonneg : 0 ≤ c⁻¹ :=
      inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ω‖)).le
    have hc_inv_le : c⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_max_left 1 ‖ω‖)
    have hgtilde : st.M_inv.toEuclideanLin (c⁻¹ • ω + noise t) + st.a =
        (1 - c⁻¹) • st.a + c⁻¹ • g + st.M_inv.toEuclideanLin (noise t) := by
      rw [map_add, map_smul, toEuclideanLin_mul_apply,
        geoClipFullRun_inv_mul gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise hh₁ h12 hγ t,
        toEuclideanLin_one_apply]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
    let α : ℝ := (1 - β₁) * c⁻¹
    have h1β₁ : 0 ≤ 1 - β₁ := sub_nonneg.mpr hβ₁_le
    have hα_nonneg : 0 ≤ α := mul_nonneg h1β₁ hc_inv_nonneg
    have hα_le : α ≤ 1 := (mul_le_mul_of_nonneg_left hc_inv_le h1β₁).trans (by linarith)
    have h1α_nonneg : 0 ≤ 1 - α := sub_nonneg.mpr hα_le
    have ha_eq : (geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise (t + 1)).a =
        (1 - α) • st.a + α • g + (1 - β₁) • st.M_inv.toEuclideanLin (noise t) := by
      rw [geoClipFullRun_succ, geoClipFullStep_a]
      change emaVecUpdate β₁ st.a (st.M_inv.toEuclideanLin (c⁻¹ • ω + noise t) + st.a) = _
      rw [hgtilde, emaVecUpdate_def]
      ext i; simp only [α, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [ha_eq, Finset.sum_range_succ, mul_add]
    have htri : ‖(1 - α) • st.a + α • g + (1 - β₁) • st.M_inv.toEuclideanLin (noise t)‖ ≤
        (1 - α) * ‖st.a‖ + α * ‖g‖ + (1 - β₁) * ‖st.M_inv.toEuclideanLin (noise t)‖ := by
      have h1 : ‖(1 - α) • st.a + α • g + (1 - β₁) • st.M_inv.toEuclideanLin (noise t)‖ ≤
          ‖(1 - α) • st.a‖ + ‖α • g‖ + ‖(1 - β₁) • st.M_inv.toEuclideanLin (noise t)‖ :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      rwa [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1α_nonneg,
        Real.norm_of_nonneg hα_nonneg, Real.norm_of_nonneg h1β₁] at h1
    have hrem : 0 ≤ α * (1 - β₁) * ∑ s ∈ Finset.range t,
        ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise s).M_inv.toEuclideanLin (noise s)‖ :=
      mul_nonneg (mul_nonneg hα_nonneg h1β₁) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hstep : (1 - α) * ‖st.a‖ + α * ‖g‖ + (1 - β₁) * ‖st.M_inv.toEuclideanLin (noise t)‖ ≤
        (1 - α) * (G + (1 - β₁) * ∑ s ∈ Finset.range t,
          ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise s).M_inv.toEuclideanLin (noise s)‖) +
        α * G + (1 - β₁) * ‖st.M_inv.toEuclideanLin (noise t)‖ := by
      gcongr; exact hgradF (idx t) st.θ
    dsimp only [st] at htri hstep hrem ⊢; linarith

/-- Uniform norm bound `‖a_t‖ ≤ G` along `geoClipFullRun` in the zero-noise regime when
`0 ≤ β₁ ≤ 1` and `∀ k θ, ‖gradF k θ‖ ≤ G`. -/
theorem geoClipFullRun_norm_a_le_of_noise_zero (G : ℝ)
    (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ)
    (hβ₁_nonneg : 0 ≤ β₁) (hβ₁_le : β₁ ≤ 1)
    (hG : 0 ≤ G) (hgradF : ∀ k θ, ‖gradF k θ‖ ≤ G)
    {t : ℕ} (hnoise : ∀ s < t, noise s = 0) :
    ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise t).a‖ ≤ G := by
  have h := geoClipFullRun_norm_a_le gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise
    G hh₁ h12 hγ hβ₁_nonneg hβ₁_le hG hgradF t
  have hzero : ∑ s ∈ Finset.range t,
      ‖(geoClipFullRun gradF η h₁ h₂ β₁ β₂ γ θ₀ idx noise s).M_inv.toEuclideanLin
        (noise s)‖ = 0 :=
    Finset.sum_eq_zero fun s hs ↦ by
      rw [hnoise s (Finset.mem_range.mp hs), map_zero, norm_zero]
  simpa [hzero] using h

end FullRun

/-! ### 6. Measurability of full-covariance GeoClip state and step -/

/-- Tuple projection of `GeoClipFullState d` onto its five Euclidean and matrix components. -/
def GeoClipFullState.toTuple {d : ℕ} (st : GeoClipFullState d) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ :=
  (st.θ, st.a, st.S, st.M, st.M_inv)

/-- Definitional expansion of `GeoClipFullState.toTuple`. -/
theorem GeoClipFullState.toTuple_def {d : ℕ} (st : GeoClipFullState d) :
    st.toTuple = (st.θ, st.a, st.S, st.M, st.M_inv) := rfl

/-- Borel-induced measurable space structure on `GeoClipFullState d` induced via
`MeasurableSpace.comap` of `GeoClipFullState.toTuple`. -/
instance instMeasurableSpaceGeoClipFullState {d : ℕ} : MeasurableSpace (GeoClipFullState d) :=
  MeasurableSpace.comap GeoClipFullState.toTuple inferInstance

private lemma measurable_matrix_toEuclideanLin {d : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin d) (Fin d) ℝ} {v : α → EuclideanSpace ℝ (Fin d)}
    (hA : Measurable A) (hv : Measurable v) :
    Measurable (fun x ↦ (A x).toEuclideanLin (v x)) := by
  have hv_coord : ∀ j : Fin d, Measurable (fun x ↦ v x j) := fun j ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hv
  have heq : (fun x ↦ (A x).toEuclideanLin (v x)) =
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, A x i j * v x j) := by
    funext x; ext i; simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        (hA.eval_matrix (i := i) (j := j)).mul (hv_coord j))

private lemma measurable_emaCovUpdate_step {d : ℕ} {α : Type*} [MeasurableSpace α] (β₂ B : ℝ)
    {S : α → Matrix (Fin d) (Fin d) ℝ} {z : α → EuclideanSpace ℝ (Fin d)}
    (hS : Measurable S) (hz : Measurable z) :
    Measurable (fun x ↦ emaCovUpdate β₂ B (S x) (z x)) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [emaCovUpdate_apply]
  have hzi : Measurable (fun x ↦ z x i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hz
  have hzj : Measurable (fun x ↦ z x j) :=
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hz
  exact (measurable_const.mul (hS.eval_matrix (i := i) (j := j))).add
    (measurable_const.mul (hzi.mul hzj))

private lemma measurable_clampEigenvalues {d : ℕ} (h₁ h₂ : ℝ) :
    Measurable (clampEigenvalues (k := d) h₁ h₂) :=
  (continuous_pi fun i ↦
    continuous_const.max (continuous_const.min (continuous_apply i))).measurable

private lemma measurable_scale_sqrt {d : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      Real.sqrt (γ / ∑ r : Fin d, Real.sqrt (p.1 r))) :=
  Real.continuous_sqrt.measurable.comp (measurable_const.div
    (Finset.measurable_sum Finset.univ fun r _ ↦
      Real.continuous_sqrt.measurable.comp ((measurable_pi_apply r).comp measurable_fst)))

private lemma measurable_iter_sqrt {d : ℕ} (i : Fin d) :
    Measurable (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      Real.sqrt (Real.sqrt (p.1 i))) :=
  Real.continuous_sqrt.measurable.comp
    (Real.continuous_sqrt.measurable.comp ((measurable_pi_apply i).comp measurable_fst))

private lemma measurable_fullTransform {d : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      fullTransform γ p.1 p.2) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [fullTransform_apply]
    exact (measurable_scale_sqrt γ).mul
      ((measurable_iter_sqrt i).inv.mul (measurable_snd.eval_matrix (i := j) (j := i)))

private lemma measurable_fullTransformInv {d : ℕ} (γ : ℝ) :
    Measurable (fun p : (Fin d → ℝ) × Matrix (Fin d) (Fin d) ℝ ↦
      fullTransformInv γ p.1 p.2) :=
  Measurable.of_eval_matrix _ fun i j ↦ by
    simp only [fullTransformInv_apply]
    exact (measurable_scale_sqrt γ).inv.mul
      ((measurable_snd.eval_matrix (i := i) (j := j)).mul (measurable_iter_sqrt j))

/-- The single-step full-covariance GeoClip state transition
`(st, g, noise) ↦ geoClipFullStep η h₁ h₂ β₁ β₂ γ st g noise` is jointly Borel measurable. -/
theorem measurable_geoClipFullStep {d : ℕ} (η h₁ h₂ β₁ β₂ γ : ℝ) :
    Measurable (fun p : GeoClipFullState d × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ geoClipFullStep η h₁ h₂ β₁ β₂ γ p.1 p.2.1 p.2.2) := by
  rw [measurable_iff_comap_le]
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  let P := GeoClipFullState d × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  let step : P → GeoClipFullState d := fun p ↦ geoClipFullStep η h₁ h₂ β₁ β₂ γ p.1 p.2.1 p.2.2
  have hst : Measurable (fun p : P ↦ p.1.toTuple) :=
    (comap_measurable GeoClipFullState.toTuple).comp measurable_fst
  have hrest := measurable_snd.comp (measurable_snd.comp hst)
  have ha := measurable_fst.comp (measurable_snd.comp hst)
  have hS := measurable_fst.comp hrest
  have hM := measurable_fst.comp (measurable_snd.comp hrest)
  have hMinv := measurable_snd.comp (measurable_snd.comp hrest)
  have hclip : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ (max 1 ‖v‖)⁻¹ • v) :=
    ((continuous_const.max continuous_norm).measurable.inv).smul measurable_id
  have hgtilde := (measurable_matrix_toEuclideanLin hMinv ((hclip.comp
    (measurable_matrix_toEuclideanLin hM ((measurable_fst.comp measurable_snd).sub ha))).add
      (measurable_snd.comp measurable_snd))).add ha
  have hS_next := measurable_emaCovUpdate_step β₂ 1 hS (hgtilde.sub ha)
  have heig := measurable_canonicalEigDecomp.comp hS_next
  have hclamped_U := ((measurable_clampEigenvalues h₁ h₂).comp (measurable_fst.comp heig)).prodMk
    (measurable_snd.comp heig)
  have htuple : Measurable (fun p : P ↦ (step p).toTuple) :=
    ((measurable_fst.comp hst).sub (hgtilde.const_smul η)).prodMk
      (((ha.const_smul β₁).add (hgtilde.const_smul (1 - β₁))).prodMk
        (hS_next.prodMk
          (((measurable_fullTransform γ).comp hclamped_U).prodMk
            ((measurable_fullTransformInv γ).comp hclamped_U))))
  exact htuple (t := t) ht

/-! ### 7. Mini-batch full-covariance GeoClip step and trajectory (Eq. (16)) -/

/-- Single mini-batch iteration step of full-covariance GeoClip with batch size `B`, scaling the
rank-one covariance update by `B` as in Section 3, Eq. (16):
`Σ_{t+1} = β₂ Σ_t + B (1 - β₂) (g̃_t - a_t)(g̃_t - a_t)ᵀ`. -/
@[simps]
noncomputable def geoClipFullBatchStep {d : ℕ} (B : ℕ) (η h₁ h₂ β₁ β₂ γ : ℝ)
    (st : GeoClipFullState d) (g_bar noise : EuclideanSpace ℝ (Fin d)) : GeoClipFullState d :=
  let ω := st.M.toEuclideanLin (g_bar - st.a)
  let g_tilde := st.M_inv.toEuclideanLin ((max 1 ‖ω‖)⁻¹ • ω + noise) + st.a
  let S_next := emaCovUpdate β₂ B st.S (g_tilde - st.a)
  let eig := canonicalEigDecomp S_next
  let lam_clamped := clampEigenvalues h₁ h₂ eig.1
  ⟨st.θ - η • g_tilde, emaVecUpdate β₁ st.a g_tilde, S_next,
   fullTransform γ lam_clamped eig.2, fullTransformInv γ lam_clamped eig.2⟩

/-- Definitional expansion of `geoClipFullBatchStep`. -/
theorem geoClipFullBatchStep_def {d : ℕ} (B : ℕ) (η h₁ h₂ β₁ β₂ γ : ℝ)
    (st : GeoClipFullState d) (g_bar noise : EuclideanSpace ℝ (Fin d)) :
    geoClipFullBatchStep B η h₁ h₂ β₁ β₂ γ st g_bar noise =
      let ω := st.M.toEuclideanLin (g_bar - st.a)
      let ω_bar := (max 1 ‖ω‖)⁻¹ • ω
      let ω_tilde := ω_bar + noise
      let g_tilde := st.M_inv.toEuclideanLin ω_tilde + st.a
      let eig := canonicalEigDecomp (emaCovUpdate β₂ B st.S (g_tilde - st.a))
      let lam_clamped := clampEigenvalues h₁ h₂ eig.1
      ⟨st.θ - η • g_tilde, emaVecUpdate β₁ st.a g_tilde,
       emaCovUpdate β₂ B st.S (g_tilde - st.a),
       fullTransform γ lam_clamped eig.2, fullTransformInv γ lam_clamped eig.2⟩ := rfl

/-- Single-sample specialization (`B = 1`) of `geoClipFullBatchStep`. -/
@[simp, grind =]
theorem geoClipFullBatchStep_one {d : ℕ} (η h₁ h₂ β₁ β₂ γ : ℝ)
    (st : GeoClipFullState d) (g noise : EuclideanSpace ℝ (Fin d)) :
    geoClipFullBatchStep 1 η h₁ h₂ β₁ β₂ γ st g noise =
      geoClipFullStep η h₁ h₂ β₁ β₂ γ st g noise := by
  simp [geoClipFullBatchStep_def, geoClipFullStep_def]

/-- Mini-batch full-covariance GeoClip trajectory `t ↦ st_t` with batch size `B`, driven by
per-sample gradient oracle `gradF`, mini-batch index schedule `batchIdx`, and noise sequence
`noise`. -/
noncomputable def geoClipFullBatchRun {d : ℕ} {ι : Type*} (B : ℕ)
    (gradF : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η h₁ h₂ β₁ β₂ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (batchIdx : ℕ → Fin B → ι) (noise : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → GeoClipFullState d
  | 0 => geoClipFullInit θ₀
  | t + 1 =>
      let st := geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise t
      let g_bar := (B : ℝ)⁻¹ • ∑ j : Fin B, gradF (batchIdx t j) st.θ
      geoClipFullBatchStep B η h₁ h₂ β₁ β₂ γ st g_bar (noise t)

section FullBatchRun

variable {d : ℕ} {ι : Type*} (B : ℕ) (gradF : ι → EuclideanSpace ℝ (Fin d) →
  EuclideanSpace ℝ (Fin d))
  (η h₁ h₂ β₁ β₂ γ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (batchIdx : ℕ → Fin B → ι)
  (noise : ℕ → EuclideanSpace ℝ (Fin d))

@[simp, grind =]
theorem geoClipFullBatchRun_zero :
    geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise 0 = geoClipFullInit θ₀ := rfl
@[simp, grind =]
theorem geoClipFullBatchRun_succ (t : ℕ) :
    geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise (t + 1) =
      let st := geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise t
      let g_bar := (B : ℝ)⁻¹ • ∑ j : Fin B, gradF (batchIdx t j) st.θ
      geoClipFullBatchStep B η h₁ h₂ β₁ β₂ γ st g_bar (noise t) := rfl
/-- Along `geoClipFullBatchRun`, the running covariance estimate `S_t` is positive definite for
all `t` whenever `0 < β₂ ≤ 1`. -/
theorem geoClipFullBatchRun_posDef_S (hβ₂_pos : 0 < β₂) (hβ₂_le : β₂ ≤ 1) (t : ℕ) :
    (geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise t).S.PosDef := by
  induction t with
  | zero => rw [geoClipFullBatchRun_zero, geoClipFullInit_S]; exact Matrix.PosDef.one
  | succ t ih =>
    rw [geoClipFullBatchRun_succ, geoClipFullBatchStep_S]
    exact posDef_emaCovUpdate hβ₂_pos hβ₂_le (Nat.cast_nonneg B) ih _
/-- Along `geoClipFullBatchRun`, `M_t * M_inv_t = 1` for all `t`. -/
theorem geoClipFullBatchRun_mul_inv [NeZero d] (hh₁ : 0 < h₁) (h12 : h₁ ≤ h₂) (hγ : 0 < γ)
    (t : ℕ) :
    (geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise t).M *
      (geoClipFullBatchRun B gradF η h₁ h₂ β₁ β₂ γ θ₀ batchIdx noise t).M_inv = 1 := by
  rcases t with _ | t
  · simp
  · rw [geoClipFullBatchRun_succ, geoClipFullBatchStep_M, geoClipFullBatchStep_M_inv]
    exact fullTransform_mul_inv (canonicalEigDecomp_orth _) (clampEigenvalues_pos hh₁ h12 _) hγ
end FullBatchRun
end Papers.arxiv_2506_06549
