module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Ayala, Nicolas Dirr, Grigorios A.
   Pavliotis, Johannes Zimmer, "Reversibility, covariance and coarse-graining for Langevin
   dynamics: On the choice of multiplicative noise", arXiv:2511.03347 (v1),
   https://arxiv.org/abs/2511.03347. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.VaryingMosco
public import Papers.arxiv_2511_03347.HigherDimProjection

import PaperLib.Analysis.Variational.VaryingFormSemigroup
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.LineDeriv.Basic

/-!
# Higher-Dimensional Slow-Fast Mosco, Resolvent, and Semigroup Averaging

This module proves the higher-dimensional Hilbert-space, Mosco, strong resolvent, and strong
semigroup convergence results from Section 4.4 of Ayala, Dirr, Pavliotis, and Zimmer
(`arXiv:2511.03347v1`) under standard Lean axioms (see `HigherDimAveragingWitness` for
symmetric-flux reversibility, the fast Poincaré inequality, and the quadratic Gaussian witness):

1. **Kuwae–Shioya Hilbert-space convergence and Kolesnikov datum**: ambient $L^2$ convergence
   `higherDimLiftHilbertConvergence`, isometric form-space convergence
   `higherDimConvHilbertSpace_formSpace`, and the Kolesnikov core-convergence datum
   `higherDimKolesnikovConvergence`.
2. **Mosco, strong resolvent, and strong semigroup convergence**: Mosco convergence of
   `higherDimSlowFastDirichletForm (n + 1)` to `higherDimEffectiveDirichletForm`
   (`higherDim_tendstoMoscoForm`), strong resolvent convergence
   (`higherDim_tendstoResolventStrong`), and strong semigroup convergence
   (`higherDim_tendstoSemigroupStrong`) in arbitrary dimensions $(d, m, d', m')$.

## Main declarations

* `Papers.arxiv_2511_03347.higherDimLiftHilbertConvergence`,
  `Papers.arxiv_2511_03347.higherDimConvHilbertSpace_formSpace`,
  `Papers.arxiv_2511_03347.higherDimLiftFormEmbedding_norm`,
  `Papers.arxiv_2511_03347.higherDimKolesnikovConvergence`.
* `Papers.arxiv_2511_03347.higherDim_tendstoMoscoForm`,
  `Papers.arxiv_2511_03347.higherDim_tendstoResolventStrong`,
  `Papers.arxiv_2511_03347.higherDim_tendstoSemigroupStrong`.

## Source correspondence

Corresponds to `main.tex` lines `936-941` (§4.4) and Appendix B
lines `1069-1162`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03347

open MeasureTheory Filter Topology Matrix Set ProbabilityTheory TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace

/-! ### Section 4.4.10: Higher-Dimensional Hilbert Space Convergence and Kolesnikov Datum -/

/-- Kuwae–Shioya convergence datum of the ambient $L^2$ Hilbert spaces
$L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu) \to L^2(\mathbb{R}^d, \mu_\infty)$ along
`higherDimLiftEmbedding`. -/
noncomputable def higherDimLiftHilbertConvergence {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) (hV : IsHigherDimConfining V) :
    Variational.HilbertConvergence (Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))
      (fun _ : ℕ ↦ Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) :=
  Variational.HilbertConvergence.ofLinearIsometry (fun _ : ℕ ↦ higherDimLiftEmbedding V Z_V hV)

/-- Definitional equality for `higherDimLiftHilbertConvergence`. -/
theorem higherDimLiftHilbertConvergence_def {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) (hV : IsHigherDimConfining V) :
    higherDimLiftHilbertConvergence V Z_V hV =
      Variational.HilbertConvergence.ofLinearIsometry
        (fun _ : ℕ ↦ higherDimLiftEmbedding V Z_V hV) := by rfl

/-- Core of `higherDimLiftHilbertConvergence` is the full space `⊤`. -/
theorem higherDimLiftHilbertConvergence_core {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) (hV : IsHigherDimConfining V) :
    (higherDimLiftHilbertConvergence V Z_V hV).core = ⊤ := by rfl

/-- Embedding action of `higherDimLiftHilbertConvergence` coincides with
`higherDimLiftEmbedding`. -/
@[simp] theorem higherDimLiftHilbertConvergence_embed_apply {d m : ℕ}
    (V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ) (Z_V : ℝ) (hV : IsHigherDimConfining V) (n : ℕ)
    (u : (higherDimLiftHilbertConvergence V Z_V hV).core) :
    (higherDimLiftHilbertConvergence V Z_V hV).embed n u =
      higherDimLiftEmbedding V Z_V hV
        (u : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) := by rfl

section HigherDimConvergence

variable {d m d' m' : ℕ}
  {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
  {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
  {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
  {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
  (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
  (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
  (hZ_cont : Continuous (avgPartitionZ V))
  (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
  (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
    Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
  {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (hell₁ : ∀ x y (ξ : Fin d → ℝ),
    c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
  (hell₂ : ∀ x y (η : Fin m → ℝ),
    c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η))

/-- Kuwae–Shioya convergence of the weighted higher-dimensional form Hilbert spaces
$H_{n+1}^1(\mu) \to H^1(\mu_\infty)$ along `higherDimLiftFormEmbedding`. -/
noncomputable def higherDimConvHilbertSpace_formSpace :
    Variational.HilbertConvergence
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).FormSpace
      (fun n : ℕ ↦
        (higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
          ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
          hc₁ hc₂ hell₁ hell₂).FormSpace) :=
  Variational.HilbertConvergence.ofLinearIsometry fun n ↦
    higherDimLiftFormEmbedding hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂ (Nat.succ_pos n)

/-- Definitional equality for `higherDimConvHilbertSpace_formSpace`. -/
theorem higherDimConvHilbertSpace_formSpace_def :
    higherDimConvHilbertSpace_formSpace hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
        hc₁ hc₂ hell₁ hell₂ =
      Variational.HilbertConvergence.ofLinearIsometry fun n ↦
        higherDimLiftFormEmbedding hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
          hc₁ hc₂ hell₁ hell₂ (Nat.succ_pos n) := by rfl

/-- Embedding action of `higherDimConvHilbertSpace_formSpace` coincides with
`higherDimLiftFormEmbedding`. -/
@[simp] theorem higherDimConvHilbertSpace_formSpace_embed_apply (n : ℕ)
    (f : (higherDimConvHilbertSpace_formSpace hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂).core) :
    (higherDimConvHilbertSpace_formSpace hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
        hc₁ hc₂ hell₁ hell₂).embed n f =
      higherDimLiftFormEmbedding hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
        hc₁ hc₂ hell₁ hell₂ (Nat.succ_pos n) (f : _) := by rfl

/-- The higher-dimensional form-space lift $\Phi_{n+1}^1$ is an exact $H^1$ isometry:
$\|\Phi_{n+1}^1 f\|_{H_{n+1}^1(\mu)} = \|f\|_{H^1(\mu_\infty)}$. -/
theorem higherDimLiftFormEmbedding_norm {n : ℕ}
    (f : (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
      hc₁ hell₁).FormSpace) :
    ‖higherDimLiftFormEmbedding hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂ (Nat.succ_pos n) f‖ = ‖f‖ :=
  LinearIsometry.norm_map _ f

/-- Kolesnikov convergence datum connecting `higherDimSlowFastDirichletForm (n + 1)` on
$L^2(\mathbb{R}^d \times \mathbb{R}^m, \mu)$ to `higherDimEffectiveDirichletForm` on
$L^2(\mathbb{R}^d, \mu_\infty)$ along `higherDimLiftHilbertConvergence` with full form core `⊤`. -/
noncomputable def higherDimKolesnikovConvergence :
    Variational.KolesnikovConvergence (higherDimLiftHilbertConvergence V Z_V hV)
      (fun n : ℕ ↦ higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂)
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁) where
  formCore := ⊤
  dense_formCore := by simp [dense_univ]
  core_mem _ := trivial
  embed_mem_domain n v := by
    rw [higherDimLiftHilbertConvergence_embed_apply]
    exact (higherDimLiftEmbedding_mem_slowFast_iff (n := n + 1) (hn := Nat.succ_pos n)
      hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂
      ((v.1 : _) : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))).mpr v.1.val.2
  tendsto_eval v := by
    have heq :
        (fun n : ℕ ↦
          (higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
            ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
            hc₁ hc₂ hell₁ hell₂).eval
            ((higherDimLiftHilbertConvergence V Z_V hV).embed n
              ⟨((v.1 : _) : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)), trivial⟩)) =
          fun _ : ℕ ↦
            (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
              hc₁ hell₁).eval ((v.1 : _) : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)) :=
      funext fun n ↦ by
        rw [higherDimLiftHilbertConvergence_embed_apply]
        exact higherDimProjDirformagrees_eval (n := n + 1) (hn := Nat.succ_pos n)
          hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂
          ((v.1 : _) : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V))
    rw [heq]
    exact tendsto_const_nhds

/-- Form core of `higherDimKolesnikovConvergence` is the full space `⊤`. -/
theorem higherDimKolesnikovConvergence_formCore :
    (higherDimKolesnikovConvergence hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂).formCore = ⊤ := by rfl

end HigherDimConvergence

/-! ### Section 4.4.11: Higher-Dimensional Mosco, Resolvent, and Semigroup Convergence -/

private lemma isSymm_mul_transpose_hd {r s : ℕ} (A : Matrix (Fin r) (Fin s) ℝ) :
    (A * A.transpose).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma posDef_of_uniformElliptic_hd {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hSymm : M.IsSymm) {c : ℝ} (hc : 0 < c)
    (hell : ∀ ξ : Fin r → ℝ, c * ∑ i : Fin r, ξ i ^ 2 ≤ dotProduct ξ (M *ᵥ ξ)) :
    M.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun ξ hξ ↦ ?_⟩; rw [star_trivial]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ
  have hsum_pos : 0 < ∑ i : Fin r, ξ i ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg (ξ i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  exact lt_of_lt_of_le (mul_pos hc hsum_pos) (hell ξ)

private lemma continuous_entrywise_matrix_inv_hd {E : Type*} [TopologicalSpace E] {r : ℕ}
    {M : E → Matrix (Fin r) (Fin r) ℝ}
    (hM_cont : ∀ i j : Fin r, Continuous (fun p ↦ M p i j))
    (hM_posDef : ∀ p : E, (M p).PosDef) :
    ∀ i j : Fin r, Continuous (fun p ↦ (M p)⁻¹ i j) := by
  have hM : Continuous M := continuous_pi fun i ↦ continuous_pi fun j ↦ hM_cont i j
  have hdet : Continuous (fun p ↦ (M p).det) := hM.matrix_det
  have hdet_ne : ∀ p : E, (M p).det ≠ 0 := fun p ↦ (hM_posDef p).det_pos.ne'
  have hadj : Continuous (fun p ↦ (M p).adjugate) := hM.matrix_adjugate
  intro i j
  have heq : (fun p ↦ (M p)⁻¹ i j) = fun p ↦ ((M p).det)⁻¹ * (M p).adjugate i j := funext fun p ↦ by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [heq]
  exact (hdet.inv₀ hdet_ne).mul ((continuous_apply j).comp ((continuous_apply i).comp hadj))

private lemma pseudoLeftInv_mul_transpose_mulVec {r s : ℕ} (S : Matrix (Fin r) (Fin s) ℝ)
    (hPos : (S * S.transpose).PosDef) (w : Fin r → ℝ) (i : Fin r) :
    ∑ ℓ : Fin s, ((S * S.transpose)⁻¹ * S) i ℓ * (∑ j : Fin r, S j ℓ * w j) = w i := by
  have h1 : ∀ ℓ : Fin s, ∑ j : Fin r, S j ℓ * w j = (S.transpose *ᵥ w) ℓ := fun ℓ ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [h1]
  change (((S * S.transpose)⁻¹ * S) *ᵥ (S.transpose *ᵥ w)) i = w i
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hPos.det_pos.ne'), Matrix.one_mulVec]

private lemma exists_common_subseq_weak_fin {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [SeparableSpace H] :
    ∀ {k : ℕ} (X : Fin k → ℕ → H) (C : ℝ), (∀ i n, ‖X i n‖ ≤ C) →
      ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ) (L : Fin k → H),
        ∀ i q, Tendsto (fun m ↦ ⟪X i (ψ m), q⟫_ℝ) atTop (𝓝 ⟪L i, q⟫_ℝ)
  | 0, _, _, _ => ⟨id, strictMono_id, Fin.elim0, fun i ↦ Fin.elim0 i⟩
  | k + 1, X, C, hX => by
    obtain ⟨ψ₁, hψ₁, L', hL'⟩ :=
      exists_common_subseq_weak_fin (fun i n ↦ X i.succ n) C (fun i n ↦ hX i.succ n)
    let C_id := Variational.HilbertConvergence.ofLinearIsometry
      (fun _ : ℕ ↦ LinearIsometry.id (R := ℝ) (E := H))
    obtain ⟨ψ₂, hψ₂, L₀, hL₀⟩ := C_id.exists_subseq_tendstoWeak
      (u := fun j ↦ X 0 (ψ₁ j)) ⟨C, fun j ↦ hX 0 (ψ₁ j)⟩
    refine ⟨ψ₁ ∘ ψ₂, hψ₁.comp hψ₂, Fin.cons L₀ L', fun i q ↦ ?_⟩
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (hL₀.tendsto_inner_embed ⟨q, trivial⟩).congr fun _ ↦ rfl
    · exact (hL' j q).comp hψ₂.tendsto_atTop

private lemma measure_restrict_ball_le_higherDimGibbs {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    (p₀ : (Fin d → ℝ) × (Fin m → ℝ)) :
    ∃ cV : ℝ, 0 < cV ∧
      volume.restrict (Metric.ball p₀ 1) ≤ (ENNReal.ofReal cV)⁻¹ • higherDimGibbsMeasure V Z_V := by
  obtain ⟨pV, _, hpV⟩ := (isCompact_closedBall p₀ 1).exists_isMinOn
    ⟨p₀, Metric.mem_closedBall_self zero_le_one⟩
    (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).continuousOn
  let cV : ℝ := Z_V⁻¹ * Real.exp (-V pV.1 pV.2)
  have hcV : 0 < cV := mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
  refine ⟨cV, hcV, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  let B : Set ((Fin d → ℝ) × (Fin m → ℝ)) := Metric.ball p₀ 1
  have hBm : MeasurableSet B := Metric.isOpen_ball.measurableSet
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul, higherDimGibbsMeasure_def,
    withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne'),
    ← lintegral_indicator_one (hs.inter hBm), ← lintegral_indicator hs]
  refine lintegral_mono_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  by_cases hps : p ∈ s
  · by_cases hpB : p ∈ B
    · simp only [Set.indicator_of_mem (Set.mem_inter hps hpB), Set.indicator_of_mem hps,
        Pi.one_apply]
      rw [← ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hcV).ne' ENNReal.ofReal_ne_top]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hpV (Metric.ball_subset_closedBall hpB))) _
    · simp [hps, hpB]
  · simp [hps]

private lemma locallyIntegrable_mul_of_memLp_higherDimGibbs {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2)) (hZ : 0 < Z_V)
    {w : (Fin d → ℝ) × (Fin m → ℝ) → ℝ} (hw_cont : Continuous w)
    (f : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)) :
    LocallyIntegrable (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ w p * (f : _ → ℝ) p) volume := by
  intro p₀
  let B : Set ((Fin d → ℝ) × (Fin m → ℝ)) := Metric.ball p₀ 1
  obtain ⟨cV, hcV, hle⟩ := measure_restrict_ball_le_higherDimGibbs hV_cont hZ p₀
  have hc_ne_top : (ENNReal.ofReal cV)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hcV).ne'
  have hf2 : MemLp (f : _ → ℝ) 2 (volume.restrict B) :=
    ((Lp.memLp f).smul_measure hc_ne_top).mono_measure hle
  have : IsFiniteMeasure (volume.restrict B) := ⟨by simpa [B] using measure_ball_lt_top⟩
  have hf1 : Integrable (f : _ → ℝ) (volume.restrict B) :=
    memLp_one_iff_integrable.mp (hf2.mono_exponent one_le_two)
  obtain ⟨pw, _, hpw⟩ := (isCompact_closedBall p₀ 1).exists_isMaxOn
    ⟨p₀, Metric.mem_closedBall_self zero_le_one⟩ hw_cont.norm.continuousOn
  have hbd : ∀ᵐ p ∂(volume.restrict B), ‖w p‖ ≤ ‖w pw‖ := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with p hp
    exact hpw (Metric.ball_subset_closedBall hp)
  exact ⟨B, Metric.ball_mem_nhds p₀ zero_lt_one, hf1.bdd_mul hw_cont.aestronglyMeasurable hbd⟩

private lemma inner_toLp_weighted_eq_volume {d m : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    {φ : (Fin d → ℝ) × (Fin m → ℝ) → ℝ} (hφ_cont : Continuous φ) (hφ_supp : HasCompactSupport φ) :
    let μ := higherDimGibbsMeasure V Z_V
    ∃ Q : Lp ℝ 2 μ, ∀ f : Lp ℝ 2 μ, ⟪f, Q⟫_ℝ = ∫ p, φ p * (f : _ → ℝ) p ∂volume := by
  intro μ
  let q : (Fin d → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ Z_V * Real.exp (V p.1 p.2) * φ p
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  have : IsFiniteMeasure μ := isFiniteMeasure_higherDimGibbsMeasure hV Z_V
  have hq_cont : Continuous q :=
    (continuous_const.mul (Real.continuous_exp.comp hV_cont)).mul hφ_cont
  have hq_mem : MemLp q 2 μ := hq_cont.memLp_of_hasCompactSupport hφ_supp.mul_left
  refine ⟨hq_mem.toLp q, fun f ↦ ?_⟩
  let ρ : (Fin d → ℝ) × (Fin m → ℝ) → ℝ := fun p ↦ Z_V⁻¹ * Real.exp (-V p.1 p.2)
  have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (ρ p)) :=
    ENNReal.measurable_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp hV_cont.neg)).measurable
  have hρ_lt : ∀ᵐ p ∂(volume : Measure ((Fin d → ℝ) × (Fin m → ℝ))), ENNReal.ofReal (ρ p) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [L2.inner_def,
    show (∫ a, ⟪(f : _ → ℝ) a, (hq_mem.toLp q : _ → ℝ) a⟫_ℝ ∂μ) =
        ∫ a, ⟪(f : _ → ℝ) a, (hq_mem.toLp q : _ → ℝ) a⟫_ℝ
          ∂volume.withDensity (fun p ↦ ENNReal.ofReal (ρ p)) by
      congr 1; exact higherDimGibbsMeasure_def V Z_V,
    integral_withDensity_eq_integral_toReal_smul hρ_meas hρ_lt]
  refine integral_congr_ae ?_
  filter_upwards [(volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
    hq_mem.coeFn_toLp] with p hp
  simp only [RCLike.inner_apply, conj_trivial]
  change (ENNReal.ofReal (ρ p)).toReal • ((hq_mem.toLp q : _ → ℝ) p * (f : _ → ℝ) p) = _
  rw [hp, ENNReal.toReal_ofReal (mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)).le, smul_eq_mul]
  dsimp only [ρ, q]
  rw [Real.exp_neg]
  field_simp [hZ.ne', (Real.exp_pos _).ne']

private lemma higherDim_weakLineDeriv_of_weak_L2_limit {d m r : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    {a : Fin r → (Fin d → ℝ) × (Fin m → ℝ) → ℝ} (ha_cont : ∀ ℓ, Continuous (a ℓ))
    (v : (Fin d → ℝ) × (Fin m → ℝ))
    {u_seq : ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    {g : Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    (hu_lim : ∀ q : Lp ℝ 2 (higherDimGibbsMeasure V Z_V),
      Tendsto (fun k ↦ ⟪u_seq k, q⟫_ℝ) atTop (𝓝 ⟪g, q⟫_ℝ))
    {W_seq : Fin r → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    {Wlim : Fin r → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    (hW_lim : ∀ ℓ q, Tendsto (fun k ↦ ⟪W_seq ℓ k, q⟫_ℝ) atTop (𝓝 ⟪Wlim ℓ, q⟫_ℝ))
    {d_seq : ℕ → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hd_weak : ∀ k, HasWeakLineDerivOn volume ⊤ (u_seq k : _ → ℝ) (d_seq k) v)
    (hd_eq : ∀ k, d_seq k =ᵐ[higherDimGibbsMeasure V Z_V]
      fun p ↦ ∑ ℓ : Fin r, a ℓ p * (W_seq ℓ k : _ → ℝ) p) :
    HasWeakLineDerivOn volume ⊤ (g : _ → ℝ)
      (fun p ↦ ∑ ℓ : Fin r, a ℓ p * (Wlim ℓ : _ → ℝ) p) v := by
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  let μ := higherDimGibbsMeasure V Z_V
  have hloc_g : LocallyIntegrable (g : _ → ℝ) volume := by
    simpa only [one_mul] using locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ
      (continuous_const (y := (1 : ℝ))) g
  have hloc_sum : ∀ W : Fin r → Lp ℝ 2 μ,
      LocallyIntegrable (fun p ↦ ∑ ℓ : Fin r, a ℓ p * (W ℓ : _ → ℝ) p) volume := fun W ↦ by
    have hfin : ∀ s : Finset (Fin r),
        LocallyIntegrable (fun p ↦ ∑ ℓ ∈ s, a ℓ p * (W ℓ : _ → ℝ) p) volume := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable _ volume)
      | insert ℓ s hℓ ih =>
        simp_rw [Finset.sum_insert hℓ]
        exact (locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ (ha_cont ℓ) (W ℓ)).add ih
    exact hfin Finset.univ
  have : Measure.IsAddHaarMeasure (volume : Measure ((Fin d → ℝ) × (Fin m → ℝ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  refine ⟨inferInstance, hloc_g.locallyIntegrableOn _, (hloc_sum Wlim).locallyIntegrableOn _,
    fun φ ↦ ?_⟩
  let dφ : 𝓓((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))), ℝ) := TestFunction.lineDerivCLM ℝ v φ
  have hdφ_eq : (dφ : _ → ℝ) = fun p ↦ lineDeriv ℝ (φ : _ → ℝ) p v :=
    funext fun _ ↦ TestFunction.lineDerivCLM_apply_of_le le_top
  obtain ⟨Q₁, hQ₁⟩ := inner_toLp_weighted_eq_volume hV hZ (hdφ_eq ▸ dφ.continuous)
    (hdφ_eq ▸ dφ.hasCompactSupport)
  choose Q₂ hQ₂ using fun ℓ : Fin r ↦ inner_toLp_weighted_eq_volume hV hZ
    ((ha_cont ℓ).mul φ.continuous) φ.hasCompactSupport.mul_left
  have hsum_inner : ∀ W : Fin r → Lp ℝ 2 μ,
      ∑ ℓ : Fin r, ⟪W ℓ, Q₂ ℓ⟫_ℝ =
        ∫ p, (φ : _ → ℝ) p • (∑ ℓ : Fin r, a ℓ p * (W ℓ : _ → ℝ) p) ∂volume := fun W ↦ by
    simp_rw [hQ₂, Pi.mul_apply]
    have hint : ∀ ℓ : Fin r,
        Integrable (fun p ↦ a ℓ p * (φ : _ → ℝ) p * (W ℓ : _ → ℝ) p) volume := fun ℓ ↦ by
      have h1 := TestFunction.integrable_smul φ
        ((locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ (ha_cont ℓ)
          (W ℓ)).locallyIntegrableOn _)
      refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [smul_eq_mul]; ring
    rw [← integral_finsetSum Finset.univ fun ℓ _ ↦ hint ℓ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hid_k : ∀ k : ℕ, ⟪u_seq k, Q₁⟫_ℝ = -∑ ℓ : Fin r, ⟪W_seq ℓ k, Q₂ ℓ⟫_ℝ := fun k ↦ by
    rw [hQ₁, hsum_inner]
    have h1 := (hd_weak k).integral_lineDeriv_smul_eq_neg_integral_smul φ
    simp_rw [smul_eq_mul] at h1 ⊢
    rw [h1]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq
      (hd_eq k)] with p hp
    rw [hp]
  have hid_lim : ⟪g, Q₁⟫_ℝ = -∑ ℓ : Fin r, ⟪Wlim ℓ, Q₂ ℓ⟫_ℝ :=
    tendsto_nhds_unique ((hu_lim Q₁).congr fun k ↦ hid_k k)
      (tendsto_finsetSum Finset.univ fun ℓ _ ↦ hW_lim ℓ (Q₂ ℓ)).neg
  simpa [smul_eq_mul] using (hQ₁ g).symm.trans (hid_lim.trans (congrArg Neg.neg (hsum_inner Wlim)))

private lemma higherDim_proj_limit_ae_eq {d m d' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ} {Z_V : ℝ}
    (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    {GX : Fin d' → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    {gxlim : Fin d' → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    (hGX_lim : ∀ ℓ q, Tendsto (fun k ↦ ⟪GX ℓ k, q⟫_ℝ) atTop (𝓝 ⟪gxlim ℓ, q⟫_ℝ))
    {dx : ℕ → Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hGX_eq : ∀ k ℓ, (GX ℓ k : _ → ℝ) =ᵐ[higherDimGibbsMeasure V Z_V]
      fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p)
    (r : Fin d') :
    let A₁ : (Fin d → ℝ) × (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ :=
      fun p ↦ (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose)⁻¹ * σ₁ p.1 p.2
    (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦
        ∑ i : Fin d, σ₁ p.1 p.2 i r * ∑ ℓ : Fin d', A₁ p i ℓ * (gxlim ℓ : _ → ℝ) p) =ᵐ[
        higherDimGibbsMeasure V Z_V]
      (gxlim r : _ → ℝ) := by
  intro A₁
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  let μ := higherDimGibbsMeasure V Z_V
  have hM₁_pos : ∀ p : (Fin d → ℝ) × (Fin m → ℝ), (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose).PosDef :=
    fun p ↦ posDef_of_uniformElliptic_hd (isSymm_mul_transpose_hd (σ₁ p.1 p.2)) hc₁ (hell₁ p.1 p.2)
  have hM₁_cont : ∀ i j : Fin d,
      Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) i j) :=
    fun i j ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun ℓ _ ↦ (hσ₁_cont i ℓ).mul (hσ₁_cont j ℓ)
  have hA₁_cont : ∀ i ℓ, Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ A₁ p i ℓ) := fun i ℓ ↦ by
    dsimp only [A₁]
    simp_rw [Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_entrywise_matrix_inv_hd hM₁_cont hM₁_pos i j).mul (hσ₁_cont j ℓ)
  let c : Fin d' → (Fin d → ℝ) × (Fin m → ℝ) → ℝ :=
    fun ℓ p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i r * A₁ p i ℓ
  have hc_cont : ∀ ℓ, Continuous (c ℓ) := fun ℓ ↦
    continuous_finsetSum _ fun i _ ↦ (hσ₁_cont i r).mul (hA₁_cont i ℓ)
  have hreord : ∀ (W : Fin d' → (Fin d → ℝ) × (Fin m → ℝ) → ℝ) p,
      ∑ i : Fin d, σ₁ p.1 p.2 i r * ∑ ℓ : Fin d', A₁ p i ℓ * W ℓ p =
        ∑ ℓ : Fin d', c ℓ p * W ℓ p := fun W p ↦ by
    simp only [c, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  let diff : (Fin d → ℝ) × (Fin m → ℝ) → ℝ :=
    fun p ↦ (∑ ℓ : Fin d', c ℓ p * (gxlim ℓ : _ → ℝ) p) - (gxlim r : _ → ℝ) p
  have hloc_sum : ∀ W : Fin d' → Lp ℝ 2 μ,
      LocallyIntegrable (fun p ↦ ∑ ℓ : Fin d', c ℓ p * (W ℓ : _ → ℝ) p) volume := fun W ↦ by
    have hfin : ∀ s : Finset (Fin d'),
        LocallyIntegrable (fun p ↦ ∑ ℓ ∈ s, c ℓ p * (W ℓ : _ → ℝ) p) volume := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (locallyIntegrable_zero : LocallyIntegrable _ volume)
      | insert ℓ s hℓ ih =>
        simp_rw [Finset.sum_insert hℓ]
        exact (locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ (hc_cont ℓ) (W ℓ)).add ih
    exact hfin Finset.univ
  have hloc_diff : LocallyIntegrable diff volume := (hloc_sum gxlim).sub (by
    simpa only [one_mul] using locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ
      (continuous_const (y := (1 : ℝ))) (gxlim r))
  have hae_vol : ∀ᵐ p ∂volume, diff p = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc_diff fun ψ hψ hψc ↦ ?_
    obtain ⟨R₀, hR₀⟩ := inner_toLp_weighted_eq_volume hV hZ hψ.continuous hψc
    choose R hR using fun ℓ : Fin d' ↦ inner_toLp_weighted_eq_volume hV hZ
      ((hc_cont ℓ).mul hψ.continuous) hψc.mul_left
    have hident : ∀ W : Fin d' → Lp ℝ 2 μ,
        (∑ ℓ : Fin d', ⟪W ℓ, R ℓ⟫_ℝ) - ⟪W r, R₀⟫_ℝ =
          ∫ p, ψ p • ((∑ ℓ : Fin d', c ℓ p * (W ℓ : _ → ℝ) p) - (W r : _ → ℝ) p) ∂volume := by
      intro W
      simp_rw [hR, hR₀, Pi.mul_apply]
      have hint_ℓ : ∀ ℓ : Fin d', Integrable (fun p ↦ c ℓ p * ψ p * (W ℓ : _ → ℝ) p) volume :=
        fun ℓ ↦ by
          have h1 := (locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ (hc_cont ℓ)
            (W ℓ)).integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
          refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
          simp only [smul_eq_mul]; ring
      have hint_r : Integrable (fun p ↦ ψ p * (W r : _ → ℝ) p) volume := by
        have hloc_r : LocallyIntegrable (fun p ↦ (W r : _ → ℝ) p) volume := by
          simpa only [one_mul] using locallyIntegrable_mul_of_memLp_higherDimGibbs hV_cont hZ
            (continuous_const (y := (1 : ℝ))) (W r)
        simpa [smul_eq_mul] using
          hloc_r.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
      rw [← integral_finsetSum Finset.univ fun ℓ _ ↦ hint_ℓ ℓ,
        ← integral_sub (integrable_finsetSum Finset.univ fun ℓ _ ↦ hint_ℓ ℓ) hint_r]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [smul_eq_mul, mul_sub, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
    have hzero_k : ∀ k : ℕ, (∑ ℓ : Fin d', ⟪GX ℓ k, R ℓ⟫_ℝ) - ⟪GX r k, R₀⟫_ℝ = 0 := fun k ↦ by
      rw [hident (fun ℓ ↦ GX ℓ k)]
      refine integral_eq_zero_of_ae ?_
      have hall : ∀ᵐ p ∂volume, ∀ ℓ : Fin d',
          (GX ℓ k : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p :=
        ae_all_iff.mpr fun ℓ ↦
          (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq (hGX_eq k ℓ)
      filter_upwards [hall] with p hp
      rw [← hreord (fun ℓ ↦ (GX ℓ k : _ → ℝ)) p]
      have hpinv : ∀ i : Fin d, ∑ ℓ : Fin d', A₁ p i ℓ * (GX ℓ k : _ → ℝ) p = dx k i p :=
        fun i ↦ by
          simp_rw [hp]
          exact pseudoLeftInv_mul_transpose_mulVec (σ₁ p.1 p.2) (hM₁_pos p) (fun j ↦ dx k j p) i
      simp_rw [hpinv, ← hp r, sub_self, smul_zero, Pi.zero_apply]
    have hlim_zero : (∑ ℓ : Fin d', ⟪gxlim ℓ, R ℓ⟫_ℝ) - ⟪gxlim r, R₀⟫_ℝ = 0 :=
      tendsto_nhds_unique
        (((tendsto_finsetSum Finset.univ fun ℓ _ ↦ hGX_lim ℓ (R ℓ)).sub (hGX_lim r R₀)).congr
          fun k ↦ hzero_k k)
        tendsto_const_nhds
    exact (hident gxlim).symm.trans hlim_zero
  filter_upwards [(higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq hae_vol] with p hp
  rw [hreord (fun ℓ ↦ (gxlim ℓ : _ → ℝ)) p]
  exact sub_eq_zero.mp hp

private lemma higherDim_mosco_subseq_extract_limit {d m d' m' : ℕ}
    {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
    {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
    {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
    {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
    (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
    (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hell₁ : ∀ x y (ξ : Fin d → ℝ),
      c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
    (hell₂ : ∀ x y (η : Fin m → ℝ),
      c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η))
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {u : ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    {u₀ : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V)}
    (hu_weak : ((higherDimLiftHilbertConvergence V Z_V hV).subseq hφ).TendstoWeak u u₀)
    {dx : ℕ → Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    {dy : ℕ → Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ}
    (hdx : ∀ k i, HasWeakLineDerivOn volume ⊤ (u k : _ → ℝ) (dx k i) (Pi.single i 1, 0))
    (hdy : ∀ k a, HasWeakLineDerivOn volume ⊤ (u k : _ → ℝ) (dy k a) (0, Pi.single a 1))
    {GX : Fin d' → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)}
    {DY : Fin m' → ℕ → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)} {B : ℝ}
    (hGX_eq : ∀ k ℓ, (GX ℓ k : _ → ℝ) =ᵐ[higherDimGibbsMeasure V Z_V]
      fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p)
    (hDY_eq : ∀ k r, (DY r k : _ → ℝ) =ᵐ[higherDimGibbsMeasure V Z_V]
      fun p ↦ ∑ a : Fin m, σ₂ p.1 p.2 a r * dy k a p)
    (hGX_bdd : ∀ ℓ k, ‖GX ℓ k‖ ≤ B) (hDY_lim : ∀ r, Tendsto (DY r) atTop (𝓝 0))
    {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    let A₁ : (Fin d → ℝ) × (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ :=
      fun p ↦ (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose)⁻¹ * σ₁ p.1 p.2
    ∃ (ψ : ℕ → ℕ) (_ : StrictMono ψ)
      (gxlim : Fin d' → Lp ℝ 2 (higherDimGibbsMeasure V Z_V)),
      (∀ ℓ q, Tendsto (fun k ↦ ⟪GX ℓ (χ (ψ k)), q⟫_ℝ) atTop (𝓝 ⟪gxlim ℓ, q⟫_ℝ)) ∧
      (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (higherDimLiftEmbedding V Z_V hV u₀ : _ → ℝ)
        (fun p ↦ ∑ ℓ : Fin d', A₁ p i ℓ * (gxlim ℓ : _ → ℝ) p) (Pi.single i 1, 0)) ∧
      (∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (higherDimLiftEmbedding V Z_V hV u₀ : _ → ℝ)
        0 (0, Pi.single a 1)) ∧
      (∀ r : Fin d', (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i r *
          ∑ ℓ : Fin d', A₁ p i ℓ * (gxlim ℓ : _ → ℝ) p) =ᵐ[higherDimGibbsMeasure V Z_V]
        (gxlim r : _ → ℝ)) := by
  intro A₁
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  let μ := higherDimGibbsMeasure V Z_V
  have : IsFiniteMeasure μ := isFiniteMeasure_higherDimGibbsMeasure hV Z_V
  have : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  have : IsSeparable μ := isSeparable_of_sigmaFinite μ
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let C_id := Variational.HilbertConvergence.ofLinearIsometry
    (fun _ : ℕ ↦ LinearIsometry.id (R := ℝ) (E := Lp ℝ 2 μ))
  obtain ⟨M, -, hM⟩ := hu_weak.bddAbove_norm
  obtain ⟨ψ₁, hψ₁, g, hg_weak⟩ := C_id.exists_subseq_tendstoWeak (u := fun k ↦ u (χ k))
    ⟨M, fun k ↦ hM (χ k)⟩
  obtain ⟨ψ₂, hψ₂, gxlim, hgx_lim⟩ := exists_common_subseq_weak_fin
    (fun ℓ j ↦ GX ℓ (χ (ψ₁ j))) B (fun ℓ j ↦ hGX_bdd ℓ (χ (ψ₁ j)))
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ : StrictMono ψ := hψ₁.comp hψ₂
  have hu_lim : ∀ q : Lp ℝ 2 μ, Tendsto (fun k ↦ ⟪u (χ (ψ k)), q⟫_ℝ) atTop (𝓝 ⟪g, q⟫_ℝ) :=
    fun q ↦ (hg_weak.tendsto_inner_embed ⟨q, trivial⟩).comp hψ₂.tendsto_atTop
  have hdy_lim : ∀ r (q : Lp ℝ 2 μ),
      Tendsto (fun k ↦ ⟪DY r (χ (ψ k)), q⟫_ℝ) atTop (𝓝 ⟪(0 : Lp ℝ 2 μ), q⟫_ℝ) := fun r q ↦ by
    have hcomp := (hDY_lim r).comp (hχ.comp hψ).tendsto_atTop
    simpa only [Function.comp_apply] using hcomp.inner (𝕜 := ℝ) (tendsto_const_nhds (x := q))
  have hM₁_pos : ∀ p : (Fin d → ℝ) × (Fin m → ℝ), (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose).PosDef :=
    fun p ↦ posDef_of_uniformElliptic_hd (isSymm_mul_transpose_hd (σ₁ p.1 p.2)) hc₁ (hell₁ p.1 p.2)
  have hM₂_pos : ∀ p : (Fin d → ℝ) × (Fin m → ℝ), (σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose).PosDef :=
    fun p ↦ posDef_of_uniformElliptic_hd (isSymm_mul_transpose_hd (σ₂ p.1 p.2)) hc₂ (hell₂ p.1 p.2)
  have hM₁_cont : ∀ i j : Fin d,
      Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose) i j) :=
    fun i j ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun ℓ _ ↦ (hσ₁_cont i ℓ).mul (hσ₁_cont j ℓ)
  have hM₂_cont : ∀ a b : Fin m,
      Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ (σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) a b) :=
    fun a b ↦ by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum _ fun r _ ↦ (hσ₂_cont a r).mul (hσ₂_cont b r)
  let A₂ : (Fin d → ℝ) × (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ :=
    fun p ↦ (σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose)⁻¹ * σ₂ p.1 p.2
  have hA₁_cont : ∀ i ℓ, Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ A₁ p i ℓ) := fun i ℓ ↦ by
    dsimp only [A₁]
    simp_rw [Matrix.mul_apply]
    exact continuous_finsetSum _ fun j _ ↦
      (continuous_entrywise_matrix_inv_hd hM₁_cont hM₁_pos i j).mul (hσ₁_cont j ℓ)
  have hA₂_cont : ∀ a r, Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ A₂ p a r) := fun a r ↦ by
    dsimp only [A₂]
    simp_rw [Matrix.mul_apply]
    exact continuous_finsetSum _ fun b _ ↦
      (continuous_entrywise_matrix_inv_hd hM₂_cont hM₂_pos a b).mul (hσ₂_cont b r)
  have hg_y : ∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (g : _ → ℝ) 0 (0, Pi.single a 1) :=
    fun a ↦ by
    have hraw := higherDim_weakLineDeriv_of_weak_L2_limit hV hZ (a := fun r p ↦ A₂ p a r)
      (fun r ↦ hA₂_cont a r) (0, Pi.single a 1) hu_lim (W_seq := fun r k ↦ DY r (χ (ψ k)))
      (Wlim := fun _ ↦ 0) hdy_lim (fun k ↦ hdy (χ (ψ k)) a) fun k ↦ by
        have hall : ∀ᵐ p ∂μ, ∀ r : Fin m',
            (DY r (χ (ψ k)) : _ → ℝ) p = ∑ b : Fin m, σ₂ p.1 p.2 b r * dy (χ (ψ k)) b p :=
          ae_all_iff.mpr fun r ↦ hDY_eq (χ (ψ k)) r
        filter_upwards [hall] with p hp
        symm
        simpa [hp, A₂] using
          pseudoLeftInv_mul_transpose_mulVec (σ₂ p.1 p.2) (hM₂_pos p) (fun b ↦ dy (χ (ψ k)) b p) a
    refine hraw.congr_ae_deriv (ae_restrict_of_ae ?_)
    have h0 : ((0 : Lp ℝ 2 μ) : _ → ℝ) =ᵐ[volume] 0 :=
      (volume_absolutelyContinuous_higherDimGibbsMeasure hV_cont hZ).ae_eq (Lp.coeFn_zero ℝ 2 μ)
    filter_upwards [h0] with p hp
    rw [Pi.zero_apply] at hp
    simp_rw [hp, mul_zero, Finset.sum_const_zero]; rfl
  obtain ⟨h, hg_eq⟩ := hasWeakLineDerivOn_zero_snd_implies_higherDimLift hV g hg_y
  have h_eq : h = u₀ := by
    have horth : ∀ w : Lp ℝ 2 (higherDimMarginalGibbsMeasure V Z_V), ⟪h, w⟫_ℝ = ⟪u₀, w⟫_ℝ :=
      fun w ↦ by
        have h1 : Tendsto (fun k ↦ ⟪u (χ (ψ k)), higherDimLiftEmbedding V Z_V hV w⟫_ℝ) atTop
            (𝓝 ⟪u₀, w⟫_ℝ) :=
          (hu_weak.tendsto_inner_embed ⟨w, trivial⟩).comp (hχ.comp hψ).tendsto_atTop
        have h2 : Tendsto (fun k ↦ ⟪u (χ (ψ k)), higherDimLiftEmbedding V Z_V hV w⟫_ℝ) atTop
            (𝓝 ⟪higherDimLiftEmbedding V Z_V hV h, higherDimLiftEmbedding V Z_V hV w⟫_ℝ) :=
          hg_eq ▸ hu_lim (higherDimLiftEmbedding V Z_V hV w)
        rw [LinearIsometry.inner_map_map] at h2
        exact (tendsto_nhds_unique h1 h2).symm
    have hdiff : ‖h - u₀‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, horth (h - u₀), sub_self]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))
  have hg_u₀ : g = higherDimLiftEmbedding V Z_V hV u₀ :=
    hg_eq.symm.trans (congrArg (higherDimLiftEmbedding V Z_V hV) h_eq)
  have hg_x : ∀ i : Fin d,
      HasWeakLineDerivOn volume ⊤ (higherDimLiftEmbedding V Z_V hV u₀ : _ → ℝ)
        (fun p ↦ ∑ ℓ : Fin d', A₁ p i ℓ * (gxlim ℓ : _ → ℝ) p) (Pi.single i 1, 0) := fun i ↦
    hg_u₀ ▸ higherDim_weakLineDeriv_of_weak_L2_limit hV hZ (a := fun ℓ p ↦ A₁ p i ℓ)
      (fun ℓ ↦ hA₁_cont i ℓ) (Pi.single i 1, 0) hu_lim (W_seq := fun ℓ k ↦ GX ℓ (χ (ψ k)))
      (Wlim := gxlim) hgx_lim (fun k ↦ hdx (χ (ψ k)) i) fun k ↦ by
        have hall : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
            (GX ℓ (χ (ψ k)) : _ → ℝ) p = ∑ j : Fin d, σ₁ p.1 p.2 j ℓ * dx (χ (ψ k)) j p :=
          ae_all_iff.mpr fun ℓ ↦ hGX_eq (χ (ψ k)) ℓ
        filter_upwards [hall] with p hp
        symm
        simpa [hp, A₁] using
          pseudoLeftInv_mul_transpose_mulVec (σ₁ p.1 p.2) (hM₁_pos p) (fun j ↦ dx (χ (ψ k)) j p) i
  have hproj : ∀ r : Fin d',
      (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i r * ∑ ℓ : Fin d', A₁ p i ℓ * (gxlim ℓ : _ → ℝ) p) =ᵐ[μ]
        (gxlim r : _ → ℝ) := fun r ↦
    higherDim_proj_limit_ae_eq hV hZ hσ₁_cont hc₁ hell₁
      (GX := fun ℓ k ↦ GX ℓ (χ (ψ k))) hgx_lim (dx := fun k ↦ dx (χ (ψ k)))
      (fun k ℓ ↦ hGX_eq (χ (ψ k)) ℓ) r
  exact ⟨ψ, hψ, gxlim, hgx_lim, hg_x, hg_u₀ ▸ hg_y, hproj⟩

section HigherDimMosco

variable {d m d' m' : ℕ}
  {V : (Fin d → ℝ) → (Fin m → ℝ) → ℝ}
  {σ₁ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin d) (Fin d') ℝ}
  {σ₂ : (Fin d → ℝ) → (Fin m → ℝ) → Matrix (Fin m) (Fin m') ℝ}
  {Z_V : ℝ} (hV : IsHigherDimConfining V) (hZ : 0 < Z_V)
  (hσ₁_cont : ∀ i j', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₁ p.1 p.2 i j'))
  (hσ₂_cont : ∀ a b', Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ σ₂ p.1 p.2 a b'))
  (hZ_cont : Continuous (avgPartitionZ V))
  (hMeff_cont : ∀ i j : Fin d, Continuous (fun x ↦ effectiveDiffMatrix V σ₁ x i j))
  (hσ₁_int : ∀ (x : Fin d → ℝ) (i j : Fin d),
    Integrable (fun y : Fin m → ℝ ↦
      Real.exp (-V x y) * (σ₁ x y * (σ₁ x y).transpose) i j) volume)
  {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
  (hell₁ : ∀ x y (ξ : Fin d → ℝ),
    c₁ * ∑ i : Fin d, ξ i ^ 2 ≤ dotProduct ξ ((σ₁ x y * (σ₁ x y).transpose) *ᵥ ξ))
  (hell₂ : ∀ x y (η : Fin m → ℝ),
    c₂ * ∑ a : Fin m, η a ^ 2 ≤ dotProduct η ((σ₂ x y * (σ₂ x y).transpose) *ᵥ η))

/-- Mosco convergence of the higher-dimensional slow-fast Dirichlet forms
`(higherDimSlowFastDirichletForm (n + 1) ...)` to `higherDimEffectiveDirichletForm` along
`higherDimLiftHilbertConvergence` (`main.tex:936-940`). -/
theorem higherDim_tendstoMoscoForm :
    (higherDimLiftHilbertConvergence V Z_V hV).TendstoMoscoForm
      (fun n : ℕ ↦ higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂)
      (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁) := by
  have hV_cont : Continuous (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ V p.1 p.2) :=
    ((isHigherDimConfining_iff V).mp hV).1.continuous
  let μ := higherDimGibbsMeasure V Z_V
  let μ_inf := higherDimMarginalGibbsMeasure V Z_V
  let Qseq : ℕ → Variational.ClosedQuadraticForm (Lp ℝ 2 μ) := fun n ↦
    higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V hV_cont hZ
      hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
  let Q := higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int hc₁ hell₁
  let K := higherDimKolesnikovConvergence hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
    hc₁ hc₂ hell₁ hell₂
  refine Variational.mosco_of_kolesnikov K fun φ hφ u u₀ hu_weak B hu_eval ↦ ?_
  have hu_dom : ∀ k, u k ∈ (Qseq (φ k)).domain := fun k ↦
    ((Qseq (φ k)).eval_ne_top_iff (u k)).mp ((hu_eval k).trans_lt (EReal.coe_lt_top B)).ne
  have hdx_ex : ∀ k, ∃ (dx : Fin d → (Fin d → ℝ) × (Fin m → ℝ) → ℝ)
      (dy : Fin m → (Fin d → ℝ) × (Fin m → ℝ) → ℝ),
      (∀ i : Fin d, HasWeakLineDerivOn volume ⊤ (u k : _ → ℝ) (dx i) (Pi.single i 1, 0)) ∧
      (∀ a : Fin m, HasWeakLineDerivOn volume ⊤ (u k : _ → ℝ) (dy a) (0, Pi.single a 1)) ∧
      (∀ ℓ : Fin d', MemLp (fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx i p) 2 μ) ∧
      (∀ r : Fin m', MemLp
        (fun p ↦ Real.sqrt ((φ k + 1 : ℕ) : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dy a p) 2 μ) :=
    fun k ↦ (mem_higherDimSlowFastDirichletForm_domain_iff (u k)).mp (hu_dom k)
  choose dx dy hdx hdy hmx hmy using hdx_ex
  let GX : Fin d' → ℕ → Lp ℝ 2 μ := fun ℓ k ↦ (hmx k ℓ).toLp _
  let GY : Fin m' → ℕ → Lp ℝ 2 μ := fun r k ↦ (hmy k r).toLp _
  let DY : Fin m' → ℕ → Lp ℝ 2 μ := fun r k ↦ (Real.sqrt ((φ k + 1 : ℕ) : ℝ))⁻¹ • GY r k
  have hGX_eq : ∀ k ℓ, (GX ℓ k : _ → ℝ) =ᵐ[μ] fun p ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p :=
    fun k ℓ ↦ (hmx k ℓ).coeFn_toLp
  have hDY_eq : ∀ k r, (DY r k : _ → ℝ) =ᵐ[μ] fun p ↦ ∑ a : Fin m, σ₂ p.1 p.2 a r * dy k a p :=
    fun k r ↦ by
      filter_upwards [Lp.coeFn_smul (Real.sqrt ((φ k + 1 : ℕ) : ℝ))⁻¹ (GY r k),
        (hmy k r).coeFn_toLp] with p hp1 hp2
      have hs_ne : Real.sqrt ((φ k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hp1, Pi.smul_apply, smul_eq_mul, hp2]
      field_simp [hs_ne]
  have hsum_dot : ∀ {p q : ℕ} (S : Matrix (Fin p) (Fin q) ℝ) (w₁ w₂ : Fin p → ℝ),
      ∑ ℓ : Fin q, (∑ i : Fin p, S i ℓ * w₁ i) * (∑ j : Fin p, S j ℓ * w₂ j) =
        dotProduct w₁ ((S * S.transpose) *ᵥ w₂) := fun S w₁ w₂ ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have h_energy : ∀ k, (∑ ℓ : Fin d', ‖GX ℓ k‖ ^ 2) + (∑ r : Fin m', ‖GY r k‖ ^ 2) ≤ max B 0 :=
    fun k ↦ by
      have hbil_le : (Qseq (φ k)).bilinear ⟨u k, hu_dom k⟩ ⟨u k, hu_dom k⟩ ≤ B := by
        have hk := hu_eval k
        rwa [(Qseq (φ k)).eval_of_mem (hu_dom k), EReal.coe_le_coe_iff] at hk
      have hcomm : ∀ a : Lp ℝ 2 μ, ‖a‖ ^ 2 = ∫ p, (a : _ → ℝ) p * (a : _ → ℝ) p ∂μ := fun a ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [RCLike.inner_apply, conj_trivial]
      have heq_bil : (Qseq (φ k)).bilinear ⟨u k, hu_dom k⟩ ⟨u k, hu_dom k⟩ =
          (∑ ℓ : Fin d', ‖GX ℓ k‖ ^ 2) + (∑ r : Fin m', ‖GY r k‖ ^ 2) := by
        rw [higherDimSlowFastDirichletForm_bilinear_eq (hdx k) (hdy k) (hdx k) (hdy k)]
        simp_rw [hcomm]
        have hintX : ∀ ℓ : Fin d', Integrable (fun p ↦ (GX ℓ k : _ → ℝ) p * (GX ℓ k : _ → ℝ) p) μ :=
          fun ℓ ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
        have hintY : ∀ r : Fin m', Integrable (fun p ↦ (GY r k : _ → ℝ) p * (GY r k : _ → ℝ) p) μ :=
          fun r ↦ (Lp.memLp _).integrable_mul (Lp.memLp _)
        rw [← integral_finsetSum _ fun ℓ _ ↦ hintX ℓ, ← integral_finsetSum _ fun r _ ↦ hintY r,
          ← integral_add (integrable_finsetSum _ fun ℓ _ ↦ hintX ℓ)
            (integrable_finsetSum _ fun r _ ↦ hintY r)]
        have hX_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
            (GX ℓ k : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p :=
          ae_all_iff.mpr fun ℓ ↦ hGX_eq k ℓ
        have hY_all : ∀ᵐ p ∂μ, ∀ r : Fin m',
            (GY r k : _ → ℝ) p =
              Real.sqrt ((φ k + 1 : ℕ) : ℝ) * ∑ a : Fin m, σ₂ p.1 p.2 a r * dy k a p :=
          ae_all_iff.mpr fun r ↦ (hmy k r).coeFn_toLp
        refine integral_congr_ae ?_
        filter_upwards [hX_all, hY_all] with p h1 h2
        congr 1
        · rw [← hsum_dot (σ₁ p.1 p.2) (fun i ↦ dx k i p) (fun i ↦ dx k i p)]
          exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h1 ℓ]
        · rw [← hsum_dot (σ₂ p.1 p.2) (fun a ↦ dy k a p) (fun a ↦ dy k a p), Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [h2 r]
          have hsq : Real.sqrt ((φ k + 1 : ℕ) : ℝ) * Real.sqrt ((φ k + 1 : ℕ) : ℝ) =
              ((φ k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
          calc ((φ k + 1 : ℕ) : ℝ) * ((∑ a, σ₂ p.1 p.2 a r * dy k a p) *
                  (∑ b, σ₂ p.1 p.2 b r * dy k b p))
              = (Real.sqrt ((φ k + 1 : ℕ) : ℝ) * Real.sqrt ((φ k + 1 : ℕ) : ℝ)) *
                  ((∑ a, σ₂ p.1 p.2 a r * dy k a p) * (∑ b, σ₂ p.1 p.2 b r * dy k b p)) := by
                  rw [hsq]
            _ = _ := by ring
      linarith [le_max_left B 0]
  have hGX_bdd : ∀ ℓ k, ‖GX ℓ k‖ ≤ Real.sqrt (max B 0) := fun ℓ k ↦
    Real.le_sqrt_of_sq_le <| by
      have h1 : ‖GX ℓ k‖ ^ 2 ≤ ∑ ℓ' : Fin d', ‖GX ℓ' k‖ ^ 2 :=
        Finset.single_le_sum (f := fun ℓ' : Fin d' ↦ ‖GX ℓ' k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
      have h2 : 0 ≤ ∑ r : Fin m', ‖GY r k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith [h_energy k]
  have hDY_lim : ∀ r, Tendsto (DY r) atTop (𝓝 0) := fun r ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle : ∀ k, ‖DY r k‖ ≤ Real.sqrt (max B 0 / (k + 1 : ℝ)) := fun k ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      have hn_pos : (0 : ℝ) < ((φ k + 1 : ℕ) : ℝ) := by positivity
      have hk_le : (k + 1 : ℝ) ≤ ((φ k + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (hφ.id_le k)
      have hGY_sq : ‖GY r k‖ ^ 2 ≤ max B 0 := by
        have h1 : ‖GY r k‖ ^ 2 ≤ ∑ r' : Fin m', ‖GY r' k‖ ^ 2 :=
          Finset.single_le_sum (f := fun r' : Fin m' ↦ ‖GY r' k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
        have h2 : 0 ≤ ∑ ℓ : Fin d', ‖GX ℓ k‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [h_energy k]
      have hDY_sq : ‖DY r k‖ ^ 2 = ((φ k + 1 : ℕ) : ℝ)⁻¹ * ‖GY r k‖ ^ 2 := by
        dsimp only [DY]
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_pow, inv_pow,
          Real.sq_sqrt (by positivity)]
      rw [hDY_sq, inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hGY_sq hn_pos.le).trans
        (div_le_div_of_nonneg_left (le_max_right B 0) (by positivity) hk_le)
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle <| by
      simpa only [mul_zero, Real.sqrt_zero, div_eq_mul_inv] using
        ((tendsto_const_nhds (x := max B 0)).mul
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ by
            simp [one_div])).sqrt
  obtain ⟨_, _, gx₀, -, hgx₀_x, hgx₀_y, hgx₀_proj⟩ :=
    higherDim_mosco_subseq_extract_limit hV hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
      hφ hu_weak hdx hdy hGX_eq hDY_eq hGX_bdd hDY_lim strictMono_id
  have hu₀_dom : u₀ ∈ Q.domain := by
    refine (higherDimLiftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont
      hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ u₀).mp ?_
    rw [mem_higherDimSlowFastDirichletForm_domain_iff]
    exact ⟨_, fun _ ↦ 0, hgx₀_x, hgx₀_y, fun r ↦ (Lp.memLp (gx₀ r)).ae_eq (hgx₀_proj r).symm,
      fun _ ↦ by simp⟩
  refine ⟨hu₀_dom, ?_⟩
  let u₀_form : Q.FormSpace := ⟨⟨u₀, hu₀_dom⟩⟩
  let u_form : ∀ k, (Qseq (φ k)).FormSpace := fun k ↦ ⟨⟨u k, hu_dom k⟩⟩
  have hΦu₀_dom : higherDimLiftEmbedding V Z_V hV u₀ ∈ (Qseq 0).domain :=
    (higherDimLiftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont hσ₂_cont
      hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ u₀).mpr hu₀_dom
  obtain ⟨dxU, dyU, hUx, hUy, hmxU, _⟩ :=
    (mem_higherDimSlowFastDirichletForm_domain_iff _).mp hΦu₀_dom
  let gxStar : Fin d' → Lp ℝ 2 μ := fun ℓ ↦ (hmxU ℓ).toLp _
  rw [Variational.HilbertConvergence.tendstoWeak_iff_bounded_and_embed]
  refine ⟨?_, fun v ↦ ?_⟩
  · obtain ⟨M, -, hM⟩ := hu_weak.bddAbove_norm
    refine ⟨Real.sqrt (M ^ 2 + max B 0), fun k ↦ Real.le_sqrt_of_sq_le ?_⟩
    rw [Variational.ClosedQuadraticForm.FormSpace.norm_sq_eq,
      Variational.ClosedQuadraticForm.FormSpace.coe_mk]
    have hbil_le : (Qseq (φ k)).bilinear (u_form k).val (u_form k).val ≤ max B 0 := by
      have hk := hu_eval k
      rw [(Qseq (φ k)).eval_of_mem (hu_dom k), EReal.coe_le_coe_iff] at hk
      exact hk.trans (le_max_left B 0)
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hM k) 2) hbil_le
  · let v₀ : Q.FormSpace := (v : Q.FormSpace)
    obtain ⟨dv₀, hdv₀, _⟩ :=
      (mem_higherDimEffectiveDirichletForm_domain_iff (v₀ : Lp ℝ 2 μ_inf)).mp v₀.val.2
    have hΦv₀_dom : higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf) ∈ (Qseq 0).domain :=
      (higherDimLiftEmbedding_mem_slowFast_iff (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont
        hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ (v₀ : Lp ℝ 2 μ_inf)).mpr v₀.val.2
    obtain ⟨dxV, _, hVx, _, hmxV, _⟩ :=
      (mem_higherDimSlowFastDirichletForm_domain_iff _).mp hΦv₀_dom
    have hv₀_comp := hasWeakLineDerivOn_comp_fst_fin (m := m) hdv₀
    have hv₀_ae := ae_restrict_of_ae (s := ((⊤ : Opens ((Fin d → ℝ) × (Fin m → ℝ))) : Set _))
      (higherDimLiftEmbedding_ae_eq_volume hV hZ (v₀ : Lp ℝ 2 μ_inf)).symm
    have hΦv_x : ∀ i : Fin d,
        HasWeakLineDerivOn volume ⊤ (higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf) : _ → ℝ)
          (fun p ↦ dv₀ i p.1) (Pi.single i 1, 0) :=
      fun i ↦ (hv₀_comp.1 i).congr_ae hv₀_ae
    have hΦv_y : ∀ a : Fin m,
        HasWeakLineDerivOn volume ⊤ (higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf) : _ → ℝ)
          0 (0, Pi.single a 1) :=
      fun a ↦ (hv₀_comp.2 a).congr_ae hv₀_ae
    have hdxV_eq : ∀ᵐ p ∂μ, ∀ i : Fin d, dxV i p = dv₀ i p.1 :=
      ae_all_iff.mpr fun i ↦ by
        have h0 := (hVx i).ae_eq (hΦv_x i)
        simp only [Opens.coe_top, Measure.restrict_univ] at h0
        exact (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq h0
    have hmv₀_2D : ∀ ℓ : Fin d',
        MemLp (fun p : (Fin d → ℝ) × (Fin m → ℝ) ↦ ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dv₀ i p.1) 2 μ :=
      fun ℓ ↦ (hmxV ℓ).ae_eq (hdxV_eq.mono fun p hp ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [hp i])
    let gv₀ : Fin d' → Lp ℝ 2 μ := fun ℓ ↦ (hmv₀_2D ℓ).toLp _
    have hL2_lim :
        Tendsto (fun k ↦ ⟪u k, higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ) atTop
          (𝓝 ⟪u₀, (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ) := hu_weak.tendsto_inner_embed ⟨v₀, trivial⟩
    have hGX_lim : ∀ ℓ : Fin d',
        Tendsto (fun k ↦ ⟪GX ℓ k, gv₀ ℓ⟫_ℝ) atTop (𝓝 ⟪gxStar ℓ, gv₀ ℓ⟫_ℝ) := fun ℓ ↦ by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨ρ, hρ, hnsρ⟩ := strictMono_subseq_of_tendsto_atTop hns
      obtain ⟨ψ, hψ, gxlim, hgx_lim, hgx_x, -, hgx_proj⟩ :=
        higherDim_mosco_subseq_extract_limit hV hZ hσ₁_cont hσ₂_cont hc₁ hc₂ hell₁ hell₂
          hφ hu_weak hdx hdy hGX_eq hDY_eq hGX_bdd hDY_lim hnsρ
      have hgx_eq : gxlim ℓ = gxStar ℓ := by
        have huniq : ∀ᵐ p ∂μ, ∀ i : Fin d,
            (∑ r : Fin d', ((σ₁ p.1 p.2 * (σ₁ p.1 p.2).transpose)⁻¹ * σ₁ p.1 p.2) i r *
              (gxlim r : _ → ℝ) p) = dxU i p :=
          ae_all_iff.mpr fun i ↦ by
            have h0 := (hgx_x i).ae_eq (hUx i)
            simp only [Opens.coe_top, Measure.restrict_univ] at h0
            exact (higherDimGibbsMeasure_absolutelyContinuous_volume V Z_V).ae_eq h0
        apply Lp.ext
        filter_upwards [hgx_proj ℓ, huniq, (hmxU ℓ).coeFn_toLp] with p hp hdx_eq hstar
        change (gxlim ℓ : _ → ℝ) p = (gxStar ℓ : _ → ℝ) p
        rw [hstar, ← hp]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hdx_eq i]
      refine ⟨fun k ↦ ρ (ψ k), ?_⟩
      simpa only [Function.comp_apply, hgx_eq] using hgx_lim ℓ (gv₀ ℓ)
    have hinner_k : ∀ k : ℕ,
        ⟪u_form k, (K.formSpaceHilbertConvergence.subseq hφ).embed k v⟫_ℝ =
          ⟪u k, higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ +
            ∑ ℓ : Fin d', ⟪GX ℓ k, gv₀ ℓ⟫_ℝ := fun k ↦ by
      rw [Variational.ClosedQuadraticForm.FormSpace.inner_def]; congr 1
      let Φv : (Qseq (φ k)).domain :=
        ⟨higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf),
          (higherDimLiftEmbedding_mem_slowFast_iff (n := φ k + 1) (hn := Nat.succ_pos (φ k))
            hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂
            (v₀ : Lp ℝ 2 μ_inf)).mpr v₀.val.2⟩
      change (Qseq (φ k)).bilinear (u_form k).val Φv = ∑ ℓ : Fin d', ⟪GX ℓ k, gv₀ ℓ⟫_ℝ
      rw [higherDimSlowFastDirichletForm_bilinear_eq (hdx k) (hdy k) hΦv_x hΦv_y]
      have hcomm : ∀ a b : Lp ℝ 2 μ, ⟪a, b⟫_ℝ = ∫ p, (a : _ → ℝ) p * (b : _ → ℝ) p ∂μ :=
        fun a b ↦ by
        rw [L2.inner_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [hcomm]
      rw [← integral_finsetSum (f := fun ℓ p ↦ (GX ℓ k : _ → ℝ) p * (gv₀ ℓ : _ → ℝ) p)
        Finset.univ fun ℓ _ ↦ (Lp.memLp (GX ℓ k)).integrable_mul (Lp.memLp (gv₀ ℓ))]
      have hX_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
          (GX ℓ k : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dx k i p :=
        ae_all_iff.mpr fun ℓ ↦ hGX_eq k ℓ
      have hV_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
          (gv₀ ℓ : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dv₀ i p.1 :=
        ae_all_iff.mpr fun ℓ ↦ (hmv₀_2D ℓ).coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [hX_all, hV_all] with p h1 h2
      have hzero : dotProduct (fun a ↦ dy k a p)
          ((σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) *ᵥ (fun _ : Fin m ↦ (0 : ℝ))) = 0 := by
        change dotProduct _ (_ *ᵥ 0) = 0; simp
      simp only [Pi.zero_apply, hzero, mul_zero, add_zero]
      rw [← hsum_dot (σ₁ p.1 p.2) (fun i ↦ dx k i p) (fun i ↦ dv₀ i p.1)]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h1 ℓ, h2 ℓ]
    have hinner_0 : ⟪u₀_form, v₀⟫_ℝ =
        ⟪u₀, (v₀ : Lp ℝ 2 μ_inf)⟫_ℝ + ∑ ℓ : Fin d', ⟪gxStar ℓ, gv₀ ℓ⟫_ℝ := by
      rw [Variational.ClosedQuadraticForm.FormSpace.inner_def]; congr 1
      rw [← higherDimProjDirformagrees_bilinear (n := 1) (hn := Nat.one_pos) hV hZ hσ₁_cont
        hσ₂_cont hZ_cont hMeff_cont hσ₁_int hc₁ hc₂ hell₁ hell₂ u₀_form.val v₀.val]
      let Φu₀ : (Qseq 0).domain := ⟨higherDimLiftEmbedding V Z_V hV u₀, hΦu₀_dom⟩
      let Φv₀ : (Qseq 0).domain :=
        ⟨higherDimLiftEmbedding V Z_V hV (v₀ : Lp ℝ 2 μ_inf), hΦv₀_dom⟩
      change (Qseq 0).bilinear Φu₀ Φv₀ = ∑ ℓ : Fin d', ⟪gxStar ℓ, gv₀ ℓ⟫_ℝ
      rw [higherDimSlowFastDirichletForm_bilinear_eq hUx hUy hΦv_x hΦv_y]
      have hcomm : ∀ a b : Lp ℝ 2 μ, ⟪a, b⟫_ℝ = ∫ p, (a : _ → ℝ) p * (b : _ → ℝ) p ∂μ :=
        fun a b ↦ by
        rw [L2.inner_def]; refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]
      simp_rw [hcomm]
      rw [← integral_finsetSum (f := fun ℓ p ↦ (gxStar ℓ : _ → ℝ) p * (gv₀ ℓ : _ → ℝ) p)
        Finset.univ fun ℓ _ ↦ (Lp.memLp (gxStar ℓ)).integrable_mul (Lp.memLp (gv₀ ℓ))]
      have hU_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
          (gxStar ℓ : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dxU i p :=
        ae_all_iff.mpr fun ℓ ↦ (hmxU ℓ).coeFn_toLp
      have hV_all : ∀ᵐ p ∂μ, ∀ ℓ : Fin d',
          (gv₀ ℓ : _ → ℝ) p = ∑ i : Fin d, σ₁ p.1 p.2 i ℓ * dv₀ i p.1 :=
        ae_all_iff.mpr fun ℓ ↦ (hmv₀_2D ℓ).coeFn_toLp
      refine integral_congr_ae ?_
      filter_upwards [hU_all, hV_all] with p h1 h2
      have hzero : dotProduct (fun a ↦ dyU a p)
          ((σ₂ p.1 p.2 * (σ₂ p.1 p.2).transpose) *ᵥ (fun _ : Fin m ↦ (0 : ℝ))) = 0 := by
        change dotProduct _ (_ *ᵥ 0) = 0; simp
      simp only [Pi.zero_apply, hzero, mul_zero, add_zero]
      rw [← hsum_dot (σ₁ p.1 p.2) (fun i ↦ dxU i p) (fun i ↦ dv₀ i p.1)]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [h1 ℓ, h2 ℓ]
    change Tendsto (fun k ↦ ⟪u_form k, (K.formSpaceHilbertConvergence.subseq hφ).embed k v⟫_ℝ)
      atTop (𝓝 ⟪u₀_form, v₀⟫_ℝ)
    rw [hinner_0]
    exact (hL2_lim.add (tendsto_finsetSum Finset.univ fun ℓ _ ↦ hGX_lim ℓ)).congr
      fun k ↦ (hinner_k k).symm

/-- Strong resolvent convergence for all $\alpha > 0$ along `higherDimLiftHilbertConvergence`
(`main.tex:936-940`). -/
theorem higherDim_tendstoResolventStrong (α : ℝ) (hα : 0 < α) :
    (higherDimLiftHilbertConvergence V Z_V hV).TendstoOpStrong
      (fun n : ℕ ↦ (higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).resolvent α hα)
      ((higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).resolvent α hα) := by
  have : IsFiniteMeasure (higherDimMarginalGibbsMeasure V Z_V) :=
    isFiniteMeasure_higherDimMarginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (Variational.tendstoMoscoForm_iff_tendstoResolventStrong
    (higherDimLiftHilbertConvergence V Z_V hV)
    (fun n : ℕ ↦ higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
      ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
      hc₁ hc₂ hell₁ hell₂)
    (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
      hc₁ hell₁)).mp
    (higherDim_tendstoMoscoForm hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂)
    α hα

/-- Strong convergence of the associated symmetric contraction semigroups for every $t > 0$ along
`higherDimLiftHilbertConvergence` (`main.tex:936-940`). -/
theorem higherDim_tendstoSemigroupStrong (t : ℝ) (ht : 0 < t) :
    (higherDimLiftHilbertConvergence V Z_V hV).TendstoOpStrong
      (fun n : ℕ ↦ ((higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
        ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
        hc₁ hc₂ hell₁ hell₂).semigroup
          (dense_higherDimSlowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n)
            hV)).op t)
      (((higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int
        hc₁ hell₁).semigroup
          (dense_higherDimEffectiveDirichletForm_domain hV)).op t) := by
  have : IsFiniteMeasure (higherDimMarginalGibbsMeasure V Z_V) :=
    isFiniteMeasure_higherDimMarginalGibbsMeasure hV Z_V
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  exact (Variational.tendstoMoscoForm_iff_tendstoSemigroupStrong
    (higherDimLiftHilbertConvergence V Z_V hV)
    (fun n : ℕ ↦ higherDimSlowFastDirichletForm (n + 1) (Nat.succ_pos n) V σ₁ σ₂ Z_V
      ((isHigherDimConfining_iff V).mp hV).1.continuous hZ hσ₁_cont hσ₂_cont
      hc₁ hc₂ hell₁ hell₂)
    (fun n ↦ dense_higherDimSlowFastDirichletForm_domain (n := n + 1) (hn := Nat.succ_pos n) hV)
    (higherDimEffectiveDirichletForm V σ₁ Z_V hV hZ hZ_cont hMeff_cont hσ₁_int hc₁ hell₁)
    (dense_higherDimEffectiveDirichletForm_domain hV)).mp
    (higherDim_tendstoMoscoForm hV hZ hσ₁_cont hσ₂_cont hZ_cont hMeff_cont hσ₁_int
      hc₁ hc₂ hell₁ hell₂)
    t ht

end HigherDimMosco

end Papers.arxiv_2511_03347
end
