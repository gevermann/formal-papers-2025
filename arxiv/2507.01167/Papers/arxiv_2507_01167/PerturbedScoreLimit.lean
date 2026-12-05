/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01167.AsymptoticLemmas
public import Papers.arxiv_2507_01167.ProjectorLimit
public import Papers.arxiv_2507_01167.SubsequenceSVD
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# Measurability, Spectral Separation, and Unconditional Perturbed Score Limit

Establishes CUE nonnegativity under positive semidefinite HAC covariance, measurability of
TSVD-regularized nuisance perturbations and random-parameter quadratic forms, spectral separation
of `\Gamma = g_\gamma' \Omega_0^{-1} g_\gamma` under full column rank, and unconditional
`\chi^2_{d - d_\gamma}` weak convergence of the TSVD-perturbed orthogonalized score quadratic
form across all identification ranks `0 \le r \le d_\gamma` (`eq:Lemma2_Res2`, `eq:AR_conv`,
`lem:LemA3`) for `arXiv:2507.01167v1` under standard Lean axioms.

## Main declarations

* `cueCriterion_nonneg_of_posSemidef`: nonnegativity of `cueCriterion` whenever `hacLongRunVar`
  is positive semidefinite (covering singular matrices under Lean's `Matrix.inv`).
* `measurable_tsvdGram`, `measurable_perturbedGamma`, `measurable_empiricalMoment_at_gamma`,
  `measurable_hacLongRunVar_at_gamma`, `measurable_projQuadForm_at_gamma`,
  `measurable_orthAnnihilator_mat`, `measurable_colSpaceProj_mat`: measurability of TSVD
  perturbations and random-`\gamma` quadratic forms.
* `posDef_transpose_mul_inv_mul_of_injective`, `exists_pos_spectrum_subset_zero_union_Ici`:
  positive definiteness and spectral gap `[2\varepsilon, \infty)` of
  `g_\gamma' \Omega_0^{-1} g_\gamma` under full column rank.
* `orthProjected_perturbed_tendstoInDistribution_chiSquared`,
  `orthProjected_perturbed_add_rem_tendstoInDistribution_chiSquared`: unconditional
  `\chi^2_{d - d_\gamma}` convergence of the perturbed orthogonalized score quadratic form.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `eq:Gamma_dot` (L826–834), `eq:gamma_til_TSVD` (L848): `measurable_tsvdGram`,
    `measurable_perturbedGamma`, `exists_pos_spectrum_subset_zero_union_Ici`.
  * Appendix B.2 & B.5, `eq:Lemma2_Res2` (L1598), `eq:AR_conv` (L2057):
    `orthProjected_perturbed_tendstoInDistribution_chiSquared`,
    `orthProjected_perturbed_add_rem_tendstoInDistribution_chiSquared`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

/-! ### 1. Nonnegativity, Measurability, and Spectral Separation (`eq:Gamma_dot`) -/

section MeasurabilityAndSpectrum

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

omit [MeasurableSpace Ω] in
/-- Whenever `hacLongRunVar k a g n β γ ω` is positive semidefinite (whether nonsingular or
singular, where Lean's `Matrix.inv` defaults to `0`), `cueCriterion k a g n β γ ω` is
nonnegative. -/
theorem cueCriterion_nonneg_of_posSemidef {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {n : ℕ} {β : Fin d_β → ℝ} {γ : Fin d_γ → ℝ} {ω : Ω}
    (hpsd : (hacLongRunVar k a g n β γ ω).PosSemidef) :
    0 ≤ cueCriterion k a g n β γ ω := by
  rw [cueCriterion_def]
  refine mul_nonneg (Nat.cast_nonneg n) ?_
  by_cases hdet : (hacLongRunVar k a g n β γ ω).det = 0
  · have hinv0 : (hacLongRunVar k a g n β γ ω)⁻¹ = 0 := by
      simp [Matrix.inv_def, hdet]
    simp [hinv0]
  · have hpd : (hacLongRunVar k a g n β γ ω).PosDef :=
      hpsd.posDef_iff_det_ne_zero.mpr hdet
    simpa only [star_trivial] using
      hpd.inv.posSemidef.dotProduct_mulVec_nonneg (empiricalMoment g n β γ ω)

private lemma measurable_matrix_inv {m : ℕ} :
    Measurable (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin m) (Fin m) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate from
    funext fun M ↦ by ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

private lemma measurable_matrix_mulVec {m n : ℕ}
    {M : Ω → Matrix (Fin m) (Fin n) ℝ} {v : Ω → Fin n → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable (fun ω ↦ M ω *ᵥ v ω) :=
  measurable_pi_iff.mpr fun i ↦ by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_sum _ fun j _ ↦
      hM.eval_matrix.mul ((measurable_pi_apply j).comp hv)

/-- Measurability of the eigenvalue-thresholded TSVD Gram operator `tsvdGram · ε`. -/
theorem measurable_tsvdGram (ε : ℝ) :
    Measurable (fun M : Matrix (Fin d_γ) (Fin d_γ) ℝ ↦ tsvdGram M ε) := by
  let F : ℕ → ℝ → ℝ := fun k x ↦ x * min 1 (max 0 (((k : ℝ) + 1) * (x - ε)))
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    continuous_id.mul
      (continuous_const.min (continuous_const.max (continuous_const.mul (continuous_id.sub
        continuous_const))))
  have hF_tend : ∀ x : ℝ, Tendsto (fun k : ℕ ↦ F k x) atTop (𝓝 (if ε < x then x else 0)) := by
    intro x
    by_cases hx : ε < x
    · simp only [hx, ↓reduceIte]
      have hx_pos : 0 < x - ε := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - ε))
      refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩)
      have hk_gt : 1 / (x - ε) < (k : ℝ) + 1 :=
        lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk)
      have hprod_ge : 1 ≤ ((k : ℝ) + 1) * (x - ε) :=
        ((div_lt_iff₀ hx_pos).mp hk_gt).le
      have hmax : max (0 : ℝ) (((k : ℝ) + 1) * (x - ε)) = ((k : ℝ) + 1) * (x - ε) :=
        max_eq_right (zero_le_one.trans hprod_ge)
      have hmin : min (1 : ℝ) (((k : ℝ) + 1) * (x - ε)) = 1 := min_eq_left hprod_ge
      simp [F, hmax, hmin]
    · simp only [hx, ↓reduceIte]
      have hle : x - ε ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
      have hfun : (fun k : ℕ ↦ F k x) = fun _ ↦ 0 := funext fun k ↦ by
        have hnp : ((k : ℝ) + 1) * (x - ε) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
        simp [F, max_eq_left hnp]
      rw [hfun]; exact tendsto_const_nhds
  simpa only [tsvdGram_def] using TauCeti.measurable_matrix_cfc_of_tendsto hF_cont hF_tend

/-- Measurability of the TSVD-regularized nuisance perturbation `perturbedGamma`. -/
theorem measurable_perturbedGamma {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {γ₀ : ℕ → Fin d_γ → ℝ} (ε : ℝ) (n : ℕ)
    (hg0 : Measurable (empiricalMoment g n (β₀ n) (γ₀ n)))
    (hJ0 : Measurable (empiricalMomentJac gJac β₀ n (γ₀ n)))
    (hom0 : Measurable (hacLongRunVar k a g n (β₀ n) (γ₀ n)))
    (hAhat : Measurable (orthJacMatrix k a g gJac β₀ γ₀ n)) :
    Measurable (perturbedGamma k a g gJac β₀ γ₀ ε n) := by
  have htr : Measurable (fun M : Matrix (Fin d) (Fin d_γ) ℝ ↦ Mᵀ) :=
    continuous_id.matrix_transpose.measurable
  have hgram : Measurable (fun ω ↦
      (empiricalMomentJac gJac β₀ n (γ₀ n) ω)ᵀ *
        (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹ *
        empiricalMomentJac gJac β₀ n (γ₀ n) ω) := by
    have h1 : Measurable (fun ω ↦
        (empiricalMomentJac gJac β₀ n (γ₀ n) ω)ᵀ *
          (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹) :=
      Measurable.of_eval_matrix _ fun i j ↦ by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        exact Finset.measurable_sum _ fun l _ ↦
          hJ0.eval_matrix.mul (measurable_matrix_inv.comp hom0).eval_matrix
    exact Measurable.of_eval_matrix _ fun i j ↦ by
      simp only [Matrix.mul_apply]
      exact Finset.measurable_sum _ fun l _ ↦ h1.eval_matrix.mul hJ0.eval_matrix
  have hpinv : Measurable (fun ω ↦
      (tsvdGram ((empiricalMomentJac gJac β₀ n (γ₀ n) ω)ᵀ *
        (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹ *
        empiricalMomentJac gJac β₀ n (γ₀ n) ω) ε).hermitianPseudoInverse) :=
    Matrix.measurable_hermitianPseudoInverse.comp ((measurable_tsvdGram ε).comp hgram)
  have hoh : Measurable (fun ω ↦ (CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹) :=
    measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp hom0)
  have hAT : Measurable (fun ω ↦ (orthJacMatrix k a g gJac β₀ γ₀ n ω)ᵀ) :=
    htr.comp hAhat
  have hstep := measurable_matrix_mulVec hpinv
    (measurable_matrix_mulVec hAT (measurable_matrix_mulVec hoh hg0))
  have hfun : perturbedGamma k a g gJac β₀ γ₀ ε n = fun ω ↦
      γ₀ n - (tsvdGram ((empiricalMomentJac gJac β₀ n (γ₀ n) ω)ᵀ *
        (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω)⁻¹ *
        empiricalMomentJac gJac β₀ n (γ₀ n) ω) ε).hermitianPseudoInverse *ᵥ
        ((orthJacMatrix k a g gJac β₀ γ₀ n ω)ᵀ *ᵥ
          ((CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γ₀ n) ω))⁻¹ *ᵥ
            empiricalMoment g n (β₀ n) (γ₀ n) ω)) :=
    funext fun ω ↦ perturbedGamma_def k a g gJac β₀ γ₀ ε n ω
  rw [hfun]
  exact measurable_const.sub hstep

private lemma measurable_eval_at_random_gamma {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
    {f : (Fin d_γ → ℝ) → Ω → α}
    (hf_meas : ∀ γ : Fin d_γ → ℝ, Measurable (f γ))
    (hf_cont : ∀ ω : Ω, Continuous (fun γ : Fin d_γ → ℝ ↦ f γ ω))
    {γEst : Ω → Fin d_γ → ℝ} (hγ : Measurable γEst) :
    Measurable (fun ω ↦ f (γEst ω) ω) :=
  (MeasureTheory.measurable_uncurry_of_continuous_of_measurable hf_cont hf_meas).comp
    (hγ.prodMk measurable_id)

/-- Measurability of the empirical moment vector evaluated at a measurable nuisance estimator
`γEst : Ω → Fin d_γ → ℝ`. -/
theorem measurable_empiricalMoment_at_gamma {d_loc : ℕ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d_loc → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {n : ℕ}
    (hg_meas : ∀ t ∈ Finset.Icc 1 n, ∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ))
    (hg_cont : ∀ t ∈ Finset.Icc 1 n, ∀ ω : Ω, Continuous (fun γ ↦ g n t (β₀ n) γ ω))
    {γEst : Ω → Fin d_γ → ℝ} (hγ : Measurable γEst) :
    Measurable (fun ω ↦ empiricalMoment g n (β₀ n) (γEst ω) ω) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [empiricalMoment_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t ht ↦ ?_)
  exact (measurable_pi_apply i).comp
    (measurable_eval_at_random_gamma (hg_meas t ht) (hg_cont t ht) hγ)

/-- Measurability of the HAC covariance matrix evaluated at a measurable nuisance estimator
`γEst : Ω → Fin d_γ → ℝ`. -/
theorem measurable_hacLongRunVar_at_gamma {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {n : ℕ}
    (hg_meas : ∀ t ∈ Finset.Icc 1 n, ∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ))
    (hg_cont : ∀ t ∈ Finset.Icc 1 n, ∀ ω : Ω, Continuous (fun γ ↦ g n t (β₀ n) γ ω))
    {γEst : Ω → Fin d_γ → ℝ} (hγ : Measurable γEst) :
    Measurable (fun ω ↦ hacLongRunVar k a g n (β₀ n) (γEst ω) ω) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp only [hacLongRunVar_apply]
  refine measurable_const.mul (Finset.measurable_sum _ fun t ht ↦
    Finset.measurable_sum _ fun s hs ↦ ?_)
  have ht_m : Measurable (fun ω ↦ g n t (β₀ n) (γEst ω) ω i) :=
    (measurable_pi_apply i).comp (measurable_eval_at_random_gamma (hg_meas t ht) (hg_cont t ht) hγ)
  have hs_m : Measurable (fun ω ↦ g n s (β₀ n) (γEst ω) ω j) :=
    (measurable_pi_apply j).comp (measurable_eval_at_random_gamma (hg_meas s hs) (hg_cont s hs) hγ)
  exact (measurable_const.mul ht_m).mul hs_m

/-- Measurability of the whitened quadratic form `n ĝ_n(γEst)' Ω̂_n(γEst)^{-1/2} Pmat
Ω̂_n(γEst)^{-1/2} ĝ_n(γEst)` evaluated at a measurable nuisance estimator `γEst` and measurable
matrix `Pmat`. -/
theorem measurable_projQuadForm_at_gamma {k : ℝ → ℝ} {a : ℕ → ℝ}
    {g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ}
    {β₀ : ℕ → Fin d_β → ℝ} {n : ℕ}
    (hg_meas : ∀ t ∈ Finset.Icc 1 n, ∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ))
    (hg_cont : ∀ t ∈ Finset.Icc 1 n, ∀ ω : Ω, Continuous (fun γ ↦ g n t (β₀ n) γ ω))
    {γEst : Ω → Fin d_γ → ℝ} (hγ : Measurable γEst)
    {Pmat : Ω → Matrix (Fin d) (Fin d) ℝ} (hP : Measurable Pmat) :
    Measurable (fun ω ↦
      let gE := empiricalMoment g n (β₀ n) (γEst ω) ω
      let omHalfInv := (CFC.sqrt (hacLongRunVar k a g n (β₀ n) (γEst ω) ω))⁻¹
      (n : ℝ) * (gE ⬝ᵥ (omHalfInv *ᵥ (Pmat ω *ᵥ (omHalfInv *ᵥ gE))))) := by
  have hgE := measurable_empiricalMoment_at_gamma hg_meas hg_cont hγ
  have hom := measurable_hacLongRunVar_at_gamma (k := k) (a := a) hg_meas hg_cont hγ
  have hoh := measurable_matrix_inv.comp (Matrix.measurable_cfc_sqrt.comp hom)
  have hm := measurable_matrix_mulVec hoh
    (measurable_matrix_mulVec hP (measurable_matrix_mulVec hoh hgE))
  simp only [dotProduct]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
    ((measurable_pi_apply i).comp hgE).mul ((measurable_pi_apply i).comp hm))

/-- Borel measurability of the column-space projector `colSpaceProj` on real matrices. -/
theorem measurable_colSpaceProj_mat :
    Measurable (colSpaceProj : Matrix (Fin d) (Fin d_γ) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hgram : Measurable (fun A : Matrix (Fin d) (Fin d_γ) ℝ ↦ Aᵀ * A) :=
    (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hpinv : Measurable (fun A : Matrix (Fin d) (Fin d_γ) ℝ ↦ (Aᵀ * A).hermitianPseudoInverse) :=
    Matrix.measurable_hermitianPseudoInverse.comp hgram
  have hmul : Measurable (fun p : Matrix (Fin d) (Fin d_γ) ℝ × Matrix (Fin d_γ) (Fin d_γ) ℝ ↦
      p.1 * p.2 * p.1ᵀ) :=
    ((continuous_fst.matrix_mul continuous_snd).matrix_mul
      continuous_fst.matrix_transpose).measurable
  exact hmul.comp (measurable_id.prodMk hpinv)

/-- Borel measurability of the orthogonal annihilator projector `orthAnnihilator` on real
matrices. -/
theorem measurable_orthAnnihilator_mat :
    Measurable (orthAnnihilator : Matrix (Fin d) (Fin d_γ) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
  measurable_const.sub measurable_colSpaceProj_mat

omit [MeasurableSpace Ω] in
/-- If `\Omega_0` is positive definite and `g_\gamma` has full column rank
(`Function.Injective gGammaLim.mulVec`), then `\Gamma = g_\gamma' \Omega_0^{-1} g_\gamma` is
positive definite. -/
theorem posDef_transpose_mul_inv_mul_of_injective {Ω₀ : Matrix (Fin d) (Fin d) ℝ}
    {gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ} (hΩ₀ : Ω₀.PosDef)
    (hfull : Function.Injective gGammaLim.mulVec) :
    (gGammaLimᵀ * Ω₀⁻¹ * gGammaLim).PosDef := by
  have hherm : (gGammaLimᵀ * Ω₀⁻¹ * gGammaLim).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial Ω₀, hΩ₀.isHermitian.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hy_ne : gGammaLim *ᵥ x ≠ 0 := fun h0 ↦ hx (hfull (h0.trans (Matrix.mulVec_zero _).symm))
  have hquad : star x ⬝ᵥ ((gGammaLimᵀ * Ω₀⁻¹ * gGammaLim) *ᵥ x) =
      star (gGammaLim *ᵥ x) ⬝ᵥ (Ω₀⁻¹ *ᵥ (gGammaLim *ᵥ x)) := by
    simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [hquad]
  exact hΩ₀.inv.dotProduct_mulVec_pos hy_ne

omit [MeasurableSpace Ω] in
/-- Spectral separation of `\Gamma = g_\gamma' \Omega_0^{-1} g_\gamma`: whenever `\Omega_0 > 0`
and `g_\gamma` has full column rank, there exists `\varepsilon > 0` such that
`\mathrm{spectrum}\,\mathbb{R}\,\Gamma \subseteq \{0\} \cup [2\varepsilon, \infty)`. -/
theorem exists_pos_spectrum_subset_zero_union_Ici {Ω₀ : Matrix (Fin d) (Fin d) ℝ}
    {gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ} (hΩ₀ : Ω₀.PosDef)
    (hfull : Function.Injective gGammaLim.mulVec) :
    ∃ ε : ℝ, 0 < ε ∧ spectrum ℝ (gGammaLimᵀ * Ω₀⁻¹ * gGammaLim) ⊆ {0} ∪ Set.Ici (2 * ε) := by
  rcases Nat.eq_zero_or_pos d_γ with rfl | hd_pos
  · refine ⟨1, zero_lt_one, fun lam hlam ↦ ?_⟩
    have hherm : (gGammaLimᵀ * Ω₀⁻¹ * gGammaLim).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
        ← Matrix.conjTranspose_eq_transpose_of_trivial Ω₀, hΩ₀.isHermitian.eq, Matrix.mul_assoc]
    rw [hherm.spectrum_real_eq_range_eigenvalues] at hlam
    obtain ⟨i, _⟩ := hlam
    exact Fin.elim0 i
  · have : Nonempty (Fin d_γ) := ⟨⟨0, hd_pos⟩⟩
    have hΓ := posDef_transpose_mul_inv_mul_of_injective hΩ₀ hfull
    refine ⟨hΓ.isHermitian.minEigenvalue / 2, half_pos hΓ.minEigenvalue_pos, fun lam hlam ↦ ?_⟩
    rw [hΓ.isHermitian.spectrum_real_eq_range_eigenvalues] at hlam
    obtain ⟨i, rfl⟩ := hlam
    exact Or.inr (by
      simpa only [Set.mem_Ici, mul_div_cancel₀ _ (two_ne_zero (α := ℝ))] using
        hΓ.isHermitian.minEigenvalue_le_eigenvalues i)

end MeasurabilityAndSpectrum

/-! ### 2. Unconditional Perturbed Score Limit (`eq:Lemma2_Res2`, `eq:AR_conv`, `lem:LemA3`) -/

section PerturbedScoreLimit

variable {Ω : Type*} [MeasurableSpace Ω] {d d_β d_γ : ℕ}

/-- Unconditional `\chi^2_{d - d_\gamma}` weak limit of the TSVD-perturbed orthogonalized score
quadratic form along any converging subsequence (`eq:Lemma2_Res2` + `lem:LemA3`), valid across all
identification ranks `0 \le r \le d_\gamma` (`d_\gamma \le d`) and all `\varepsilon > 0`. -/
theorem orthProjected_perturbed_tendstoInDistribution_chiSquared [NeZero d]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) P') :
    TendstoInDistribution
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
        let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
        let omTildeHalfInv :=
          (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
        (subseq m : ℝ) *
          (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))))
      atTop W (fun m ↦ P (subseq m)) P' := by
  have hsub := hH0.2.2.2.2.2.1
  have hMeas0 : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      Measurable (g n t (β₀ n) (γ₀ n)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)) :=
    fun n t hn ht ↦ ⟨(hMeas n t hn ht).1 (γ₀ n), (hMeas n t hn ht).2⟩
  have hbase := orthProjected_score_tendstoInDistribution_of_hasLaw_chiSquared P Θ hk a g gJac
    β₀ γ₀ subseq βLim γLim ΩLim ΛVLim SigmaSeq SigmaLim hd hsub hMeas0 hLp hOmega hLambda hCLT hW
  have hg0 := empiricalMoment_bigO_of_holdsJointCLT hsub hCLT
  have hdiff := (isLittleOInProb_one_iff _ _).mp
    (orthProjected_tilde_eq_hat_o_p hk.2.2.1 hε hH0 hOmega hJ hLambda hg0)
  have hAEM : ∀ m : ℕ, AEMeasurable (fun ω ↦
      let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
      let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
      let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
      let omTildeHalfInv :=
        (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
      (subseq m : ℝ) *
        (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))))
      (P (subseq m)) := fun m ↦ by
    rcases Nat.eq_zero_or_pos (subseq m) with h0 | hpos
    · simp only [h0, Nat.cast_zero, zero_mul]; exact aemeasurable_const
    · have hγT := measurable_perturbedGamma (k := k) (a := a) ε (subseq m)
        (measurable_empiricalMoment hMeas0 (subseq m))
        (measurable_empiricalMomentJac hMeas0 (subseq m))
        (measurable_hacLongRunVar (k := k) (a := a) hMeas0 (subseq m))
        (measurable_orthJacMatrix (k := k) (a := a) hMeas0 (subseq m))
      have hM := measurable_orthAnnihilator_mat.comp
        (measurable_orthJacMatrix (k := k) (a := a) hMeas0 (subseq m))
      exact (measurable_projQuadForm_at_gamma (k := k) (a := a)
        (fun t ht ↦ (hMeas (subseq m) t hpos ht).1)
        (fun t _ ω ↦ (hH0.2.1 (subseq m) t ω (β₀ (subseq m))).continuous)
        hγT hM).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hbase hAEM
    fun δ hδ ↦ (hdiff δ hδ).congr fun m ↦ ?_
  simp only [Real.dist_eq, Real.norm_eq_abs]

/-- Adding any `o_p(1)` remainder (such as `\varpi_{n_k}` when `g_\gamma` has full column rank)
preserves the `\chi^2_{d - d_\gamma}` weak limit (`eq:AR_conv`, L2057). -/
theorem orthProjected_perturbed_add_rem_tendstoInDistribution_chiSquared [NeZero d]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {W : Ω' → ℝ}
    (P : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (P n)]
    (Θ : Set ((Fin d_β → ℝ) × (Fin d_γ → ℝ)))
    {k : ℝ → ℝ} (hk : IsStandardHACKernel k) (a : ℕ → ℝ)
    (g : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Fin d → ℝ)
    (gJac : ℕ → ℕ → (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Ω → Matrix (Fin d) (Fin d_γ) ℝ)
    (β₀ : ℕ → Fin d_β → ℝ) (γ₀ : ℕ → Fin d_γ → ℝ)
    (subseq : ℕ → ℕ) (βLim : Fin d_β → ℝ) (γLim : Fin d_γ → ℝ)
    (ΩLim : (Fin d_β → ℝ) → (Fin d_γ → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (gGammaLim : Matrix (Fin d) (Fin d_γ) ℝ)
    (ΛVLim : Matrix (Fin d × Fin d) (Fin d_γ) ℝ)
    (SigmaSeq : ℕ → Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (SigmaLim : Matrix (Fin d ⊕ (Fin d_γ × Fin d)) (Fin d ⊕ (Fin d_γ × Fin d)) ℝ)
    (hd : d_γ ≤ d) {ε : ℝ} (hε : 0 < ε)
    (hMeas : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ γ : Fin d_γ → ℝ, Measurable (g n t (β₀ n) γ)) ∧ Measurable (gJac n t (β₀ n) (γ₀ n)))
    (hLp : ∀ n t, 1 ≤ n → t ∈ Finset.Icc 1 n →
      (∀ i, MemLp (fun ω ↦ pseudoResidual g β₀ γ₀ n t ω i) 2 (P n)) ∧
      (∀ i j, MemLp (fun ω ↦ jacResidual (P n) gJac β₀ γ₀ n t ω i j) 2 (P n)))
    (hH0 : HoldsNullMomentCond P Θ g gJac β₀ γ₀ subseq βLim γLim)
    (hOmega : HoldsOmegaConv P Θ k a g β₀ γ₀ subseq βLim γLim ΩLim)
    (hJ : HoldsJacConv P gJac β₀ γ₀ subseq gGammaLim)
    (hLambda : HoldsLambdaConv P k a g gJac β₀ γ₀ subseq ΛVLim)
    (hCLT : HoldsJointCLT P g gJac β₀ γ₀ subseq SigmaSeq SigmaLim)
    (hW : HasLaw W (TauCeti.Probability.chiSquaredMeasure ((d : ℝ) - (d_γ : ℝ))) P')
    {rem : ℕ → Ω → ℝ} (hrem_meas : ∀ m : ℕ, AEMeasurable (rem m) (P (subseq m)))
    (hrem_o : IsLittleOInProb (fun m ↦ P (subseq m)) rem 1) :
    TendstoInDistribution
      (fun m ω ↦
        let Ahat := orthJacMatrix k a g gJac β₀ γ₀ (subseq m) ω
        let γTilde := perturbedGamma k a g gJac β₀ γ₀ ε (subseq m) ω
        let gTilde := empiricalMoment g (subseq m) (β₀ (subseq m)) γTilde ω
        let omTildeHalfInv :=
          (CFC.sqrt (hacLongRunVar k a g (subseq m) (β₀ (subseq m)) γTilde ω))⁻¹
        (subseq m : ℝ) *
          (gTilde ⬝ᵥ (omTildeHalfInv *ᵥ (orthAnnihilator Ahat *ᵥ (omTildeHalfInv *ᵥ gTilde)))) +
          rem m ω)
      atTop W (fun m ↦ P (subseq m)) P' := by
  have hbase := orthProjected_perturbed_tendstoInDistribution_chiSquared P Θ hk a g gJac β₀ γ₀
    subseq βLim γLim ΩLim gGammaLim ΛVLim SigmaSeq SigmaLim hd hε hMeas hLp hH0 hOmega hJ
    hLambda hCLT hW
  have hrem_p := (isLittleOInProb_one_iff _ _).mp hrem_o
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hbase
    (fun m ↦ (hbase.forall_aemeasurable m).add (hrem_meas m)) fun δ hδ ↦ (hrem_p δ hδ).congr
    fun m ↦ ?_
  simp only [Real.dist_eq, Real.norm_eq_abs, add_sub_cancel_left]

end PerturbedScoreLimit

end Papers.arxiv_2507_01167
