module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Roques, Samuel Gruffaz, Kyurae Kim,
   Alain Oliviero-Durmus, Laurent Oudre, "Personalized Convolutional Dictionary Learning of
   Physiological Time Series", arXiv:2503.07687 (v1), https://arxiv.org/abs/2503.07687. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Probability.Tightness
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2503_07687.Defs
public import Papers.arxiv_2503_07687.Model
public import Papers.arxiv_2503_07687.TimeWarping
public import Papers.arxiv_2503_07687.TimeWarpingAssumptions
public import Papers.arxiv_2503_07687.WeightedStrongLaw

import PaperLib.Statistics.LinearModel.MultipleOLS
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Convergence Guarantees for the PerCDL Common-Atom Maximum Likelihood Estimator

Formalizes Section 2.5 (`theorem:convergence1`) and Appendix A.2.3 (`theorem:convergence`) of
`arXiv:2503.07687v1`: `normalizedSigma`, `negLogLik` (`negLogLik_isMinOn_iff`), a.s. eigenvalue
convergence and eventual invertibility (`theorem_convergence_invertible`), conditional MLE error
decomposition (`federatedPerCduUpdate_sub_eq`), repaired Gaussian law
$\mathcal{N}(\phi_*, \sigma^2 \Sigma_{S,p}^{-1})$ (`mlePhi_map_eq_multivariateGaussian`), trace
bound, $L^2$ MSE, counterexample at $\sigma = 2$ (`not_theorem_convergence_sigma_sq_one`),
product-space theorems (`theorem_convergence`, `theorem_convergence1`), and joint non-vacuity
witness (`convergence_timeWarp_nonVacuity_witness`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
See `main.tex` (lines 383–386 and 807–857) and the
`## Formalization Notes` section of `Papers/arxiv-2503.07687/README.md` for details on the
missing $\sigma^2$ covariance factor.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix InnerProductSpace Topology ENNReal Kronecker

namespace Papers.arxiv_2503_07687

/-! ### 1. Normalized Gram Matrix and Gaussian Negative Log-Likelihood -/

section NormalizedSigmaAndNegLogLik

/-- Sample-size-normalized empirical Gram matrix $\Sigma_{S,p} / \sum_{s=1}^S p_s$. -/
noncomputable def normalizedSigma {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (S : ℕ) : Matrix ι ι ℝ :=
  (totalObsCount p S : ℝ)⁻¹ • globalSigma S p LOp a

lemma normalizedSigma_def {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ)
    (a : ℕ → Θ) (S : ℕ) :
    normalizedSigma p LOp a S = (totalObsCount p S : ℝ)⁻¹ • globalSigma S p LOp a := by rfl

@[simp]
lemma normalizedSigma_apply {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ)
    (a : ℕ → Θ) (S : ℕ) (i j : ι) :
    normalizedSigma p LOp a S i j = (totalObsCount p S : ℝ)⁻¹ * globalSigma S p LOp a i j := by rfl

lemma normalizedSigma_eq_weighted_sum {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (S : ℕ) :
    normalizedSigma p LOp a S =
      (totalObsCount p S : ℝ)⁻¹ • ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • gramAt LOp (a s) := by
  rw [normalizedSigma_def, globalSigma_def]; simp_rw [clientSigma_def]

lemma normalizedSigma_isSymm {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (S : ℕ) : (normalizedSigma p LOp a S).IsSymm := by
  rw [normalizedSigma_def, Matrix.IsSymm, Matrix.transpose_smul, globalSigma_isSymm S p LOp a]

lemma normalizedSigma_isHermitian {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (S : ℕ) : (normalizedSigma p LOp a S).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (normalizedSigma_isSymm p LOp a S)

lemma normalizedSigma_posSemidef {Θ ι : Type*} [Fintype ι] (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (S : ℕ) : (normalizedSigma p LOp a S).PosSemidef := by
  rw [normalizedSigma_def]
  exact (globalSigma_posSemidef S p LOp a).smul (inv_nonneg.mpr (Nat.cast_nonneg _))

lemma globalSigma_eq_smul_normalizedSigma {Θ ι : Type*} [Fintype ι] {S : ℕ}
    {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) (hS : 1 ≤ S)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) :
    globalSigma S p LOp a = (totalObsCount p S : ℝ) • normalizedSigma p LOp a S := by
  have hpos : (0 : ℝ) < (totalObsCount p S : ℝ) := by exact_mod_cast totalObsCount_pos hp hS
  rw [normalizedSigma_def, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Gaussian negative log-likelihood objective up to an additive constant in `(y, sigma)`. -/
noncomputable def negLogLik {Θ ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (sigma : ℝ) (phi : EuclideanSpace ℝ ι) : ℝ :=
  (∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
    ‖y s j - (LOp (a s)).toEuclideanLin phi‖ ^ 2) / (2 * sigma ^ 2) +
    ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * sigma ^ 2)) / 2

lemma negLogLik_def {Θ ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι)
    (sigma : ℝ) (phi : EuclideanSpace ℝ ι) :
    negLogLik S p LOp a y sigma phi =
      (∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ‖y s j - (LOp (a s)).toEuclideanLin phi‖ ^ 2) / (2 * sigma ^ 2) +
        ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi * sigma ^ 2)) / 2 := by rfl

/-- Under `0 < sigma` and `(globalSigma S p LOp a).PosDef`, `federatedPerCduUpdate` is the unique
global minimizer of `negLogLik`. -/
theorem negLogLik_isMinOn_iff {Θ ι : Type*} [Fintype ι] [DecidableEq ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (y : ℕ → ℕ → EuclideanSpace ℝ ι) {sigma : ℝ}
    (hsigma : 0 < sigma) (hSigma : (globalSigma S p LOp a).PosDef) (phi : EuclideanSpace ℝ ι) :
    IsMinOn (negLogLik S p LOp a y sigma) Set.univ phi ↔
      phi = federatedPerCduUpdate S p LOp a y := by
  have hd : 0 < 2 * sigma ^ 2 := by positivity
  refine Iff.trans ?_ (federatedPerCduUpdate_isMinOn S p LOp a y hSigma phi)
  simp only [isMinOn_iff, Set.mem_univ, forall_true_left, negLogLik_def]
  exact ⟨fun h ψ ↦ (div_le_div_iff_of_pos_right hd).mp ((add_le_add_iff_right _).mp (h ψ)),
    fun h ψ ↦ (add_le_add_iff_right _).mpr ((div_le_div_iff_of_pos_right hd).mpr (h ψ))⟩

end NormalizedSigmaAndNegLogLik

/-! ### 2. Almost-Sure Eigenvalue Convergence and Eventual Invertibility -/

section EigenvalueAndInvertibility

lemma posDef_globalSigma_of_minEigenvalue_normalizedSigma_pos {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {S : ℕ} {p : ℕ → ℕ} {C : ℝ}
    (hp : BoundedObsCounts p C) (hS : 1 ≤ S) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hpos : 0 < (normalizedSigma_isHermitian p LOp a S).minEigenvalue) :
    (normalizedSigma p LOp a S).PosDef ∧ (globalSigma S p LOp a).PosDef ∧
      IsUnit (globalSigma S p LOp a) := by
  have hnorm_pd : (normalizedSigma p LOp a S).PosDef :=
    (normalizedSigma_isHermitian p LOp a S).posDef_iff_minEigenvalue_pos.mpr hpos
  have htot : (0 : ℝ) < (totalObsCount p S : ℝ) := by exact_mod_cast totalObsCount_pos hp hS
  have hglob_pd : (globalSigma S p LOp a).PosDef := by
    rw [globalSigma_eq_smul_normalizedSigma hp hS LOp a]; exact hnorm_pd.smul htot
  exact ⟨hnorm_pd, hglob_pd, hglob_pd.isUnit⟩

private lemma minEigenvalue_tendsto_of_entrywise {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {p : ℕ → ℕ} (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian)
    (htend : ∀ i j : ι, Tendsto (fun S ↦ normalizedSigma p LOp a S i j) atTop (𝓝 (M i j))) :
    Tendsto (fun S ↦ (normalizedSigma_isHermitian p LOp a S).minEigenvalue)
      atTop (𝓝 hM.minEigenvalue) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set δ : ℝ := ε / (2 * (Fintype.card ι : ℝ))
  have hev : ∀ᶠ S in atTop, ∀ i j : ι, ‖normalizedSigma p LOp a S i j - M i j‖ ≤ δ :=
    (eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦
      Metric.tendsto_nhds.mp (htend i j) δ (by positivity)).mono fun S hS i j ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]; exact (hS i j).le
  refine hev.mono fun S hS ↦ ?_
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    ((normalizedSigma_isHermitian p LOp a S).abs_minEigenvalue_sub_le_of_entry_le hM hS)
    (by dsimp [δ]; field_simp [hcard_pos.ne']; linarith)

/-- Part 1 of `theorem:convergence`: almost-sure entrywise convergence of `normalizedSigma`,
minimum eigenvalue convergence to `ρ > 0`, and eventual positive definiteness/invertibility of
`globalSigma S p LOp a`. -/
theorem theorem_convergence_invertible {Ω Θ ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω → Θ} {p : ℕ → ℕ} {C : ℝ}
    (hL : IsStructureLaw ν LOp)
    (hindep : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ)
    (hident : ∀ s, 1 ≤ s → HasLaw (a s) ν μ) (hp : BoundedObsCounts p C) :
    let ρ : ℝ := (expectedGram_isHermitian ν LOp).minEigenvalue
    0 < ρ ∧ ∀ᵐ ω ∂μ,
      (∀ i j : ι, Tendsto (fun S ↦ normalizedSigma p LOp (fun s ↦ a s ω) S i j)
        atTop (𝓝 (expectedGram ν LOp i j))) ∧
      Tendsto (fun S ↦ (normalizedSigma_isHermitian p LOp (fun s ↦ a s ω) S).minEigenvalue)
        atTop (𝓝 ρ) ∧
      ∃ S_tilde ≥ 1, ∀ S ≥ S_tilde, (globalSigma S p LOp (fun s ↦ a s ω)).PosDef ∧
        IsUnit (globalSigma S p LOp (fun s ↦ a s ω)) := by
  have hρ_pos : 0 < (expectedGram_isHermitian ν LOp).minEigenvalue :=
    (isStructureLaw_iff.mp hL).2.2.minEigenvalue_pos
  refine ⟨hρ_pos, ?_⟩
  filter_upwards [weighted_slln_ae_sigma hL hindep hident hp] with ω hω
  have hentry : ∀ i j : ι, Tendsto (fun S ↦ normalizedSigma p LOp (fun s ↦ a s ω) S i j)
      atTop (𝓝 (expectedGram ν LOp i j)) := fun i j ↦
    (hω i j).congr fun S ↦ by rw [normalizedSigma_eq_weighted_sum]
  have heig := minEigenvalue_tendsto_of_entrywise LOp (fun s ↦ a s ω)
    (expectedGram_isHermitian ν LOp) hentry
  obtain ⟨S_tilde, hS_tilde⟩ := eventually_atTop.mp
    ((heig.eventually (Ioi_mem_nhds hρ_pos)).and (eventually_ge_atTop 1))
  exact ⟨hentry, heig, S_tilde, (hS_tilde S_tilde le_rfl).2, fun S hS ↦
    (posDef_globalSigma_of_minEigenvalue_normalizedSigma_pos hp (hS_tilde S hS).2
      LOp (fun s ↦ a s ω) (hS_tilde S hS).1).2⟩

end EigenvalueAndInvertibility

/-! ### 3. Conditional MLE Decomposition, Repaired Gaussian Law, L2 MSE, and Counterexample -/

section ConditionalLawAndMSE

private lemma sum_toEuclideanLin {ι κ : Type*} [Fintype ι] [DecidableEq ι] (F : Finset κ)
    (M : κ → Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (∑ k ∈ F, M k).toEuclideanLin x = ∑ k ∈ F, (M k).toEuclideanLin x := by
  induction F using Finset.cons_induction <;> simp [*]

private lemma toEuclideanLin_mul_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) : (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by ext i; simp

private lemma inj_sigma_Icc (S : ℕ) (p : ℕ → ℕ) : Function.Injective
    (fun sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1)) ↦ (sj.1.1, sj.2.1)) := by
  intro ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ h
  obtain rfl : s₁ = s₂ := Subtype.ext (Prod.mk.inj h).1
  exact congrArg _ (Subtype.ext (Prod.mk.inj h).2)

/-- Conditional MLE estimation error decomposition: when `globalSigma S p LOp a` is positive
definite and `y s j = L(a s) φ_star + eps s j`,
`mlePhi - φ_star = ∑_{s=1}^S ∑_{j=1}^{p_s} (Σ_{S,p}⁻¹ L(a s)ᵀ) eps s j`. -/
theorem federatedPerCduUpdate_sub_eq {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hSigma : (globalSigma S p LOp a).PosDef) (φ_star : EuclideanSpace ℝ ι)
    (eps : ℕ → ℕ → EuclideanSpace ℝ ι) :
    federatedPerCduUpdate S p LOp a (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j) -
        φ_star =
      ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ).toEuclideanLin (eps s j) := by
  have hPhi : globalPhi S p LOp a (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j) =
      (globalSigma S p LOp a).toEuclideanLin φ_star +
        ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s), (LOp (a s))ᵀ.toEuclideanLin (eps s j) := by
    rw [globalPhi_def, globalSigma_def]; simp_rw [clientPhi_def, map_add, Finset.sum_add_distrib]
    congr 1; rw [sum_toEuclideanLin]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ,
      clientSigma_def, gramAt_def, map_smul, LinearMap.smul_apply, toEuclideanLin_mul_apply]
  rw [federatedPerCduUpdate_def, hPhi, map_add, ← toEuclideanLin_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'),
    toEuclideanLin_one_apply, add_sub_cancel_left, map_sum]
  exact Finset.sum_congr rfl fun s _ ↦
    (map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ (toEuclideanLin_mul_apply _ _ _).symm)

/-- Trace upper bound for positive definite matrices:
`A⁻¹.trace ≤ (Fintype.card ι : ℝ) / hA.isHermitian.minEigenvalue`. -/
theorem trace_inv_le_card_div_minEigenvalue_of_posDef {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    A⁻¹.trace ≤ (Fintype.card ι : ℝ) / hA.isHermitian.minEigenvalue := by
  have hdiag : ∀ i : ι, A⁻¹ i i ≤ hA.isHermitian.minEigenvalue⁻¹ := fun i ↦ by
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
    have hy_norm : ‖A⁻¹.toEuclideanLin e‖ ≤ hA.isHermitian.minEigenvalue⁻¹ := by
      simpa only [he_norm, mul_one] using hA.norm_toEuclideanLin_inv_le e
    calc A⁻¹ i i = ⟪e, A⁻¹.toEuclideanLin e⟫_ℝ := by
          dsimp [e]; rw [EuclideanSpace.inner_single_left]
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ ≤ ‖e‖ * ‖A⁻¹.toEuclideanLin e‖ := real_inner_le_norm e _
      _ = ‖A⁻¹.toEuclideanLin e‖ := by rw [he_norm, one_mul]
      _ ≤ hA.isHermitian.minEigenvalue⁻¹ := hy_norm
  calc A⁻¹.trace = ∑ i : ι, A⁻¹ i i := by rfl
    _ ≤ ∑ _i : ι, hA.isHermitian.minEigenvalue⁻¹ := Finset.sum_le_sum fun i _ ↦ hdiag i
    _ = (Fintype.card ι : ℝ) / hA.isHermitian.minEigenvalue := by simp [div_eq_mul_inv]

/-- Specialization of `trace_inv_le_card_div_minEigenvalue_of_posDef` to `globalSigma`. -/
theorem trace_inv_le_card_div_minEigenvalue {Θ ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (S : ℕ) (p : ℕ → ℕ)
    (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ) (hSigma : (globalSigma S p LOp a).PosDef) :
    (globalSigma S p LOp a)⁻¹.trace ≤
      (Fintype.card ι : ℝ) / hSigma.isHermitian.minEigenvalue :=
  trace_inv_le_card_div_minEigenvalue_of_posDef hSigma

private lemma sum_inv_gram_inv_eq_inv {Θ ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hSigma : (globalSigma S p LOp a).PosDef) :
    (∑ sj : (Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1))),
        ((globalSigma S p LOp a)⁻¹ * (LOp (a sj.1.1))ᵀ) *
          ((globalSigma S p LOp a)⁻¹ * (LOp (a sj.1.1))ᵀ)ᵀ) = (globalSigma S p LOp a)⁻¹ := by
  have hsymm : ((globalSigma S p LOp a)⁻¹)ᵀ = (globalSigma S p LOp a)⁻¹ := hSigma.inv.isHermitian.eq
  have hterm : ∀ s, ((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ) *
      ((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ)ᵀ =
      (globalSigma S p LOp a)⁻¹ * gramAt LOp (a s) * (globalSigma S p LOp a)⁻¹ := fun s ↦ by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, hsymm, gramAt_def]
    simp [Matrix.mul_assoc]
  rw [Fintype.sum_sigma]; dsimp only
  calc ∑ s : ↥(Finset.Icc 1 S), ∑ _j : ↥(Finset.Icc 1 (p s.1)), _
      = ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) • ((globalSigma S p LOp a)⁻¹ * gramAt LOp (a s) *
          (globalSigma S p LOp a)⁻¹) := by
        rw [← Finset.sum_coe_sort (Finset.Icc 1 S)]; refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Nat.card_Icc,
          add_tsub_cancel_right, ← Nat.cast_smul_eq_nsmul ℝ, hterm s.1]
    _ = (globalSigma S p LOp a)⁻¹ * (globalSigma S p LOp a) * (globalSigma S p LOp a)⁻¹ := by
        rw [globalSigma_def]
        simp_rw [Matrix.mul_sum, Matrix.sum_mul, clientSigma_def, Matrix.mul_smul, Matrix.smul_mul]
    _ = (globalSigma S p LOp a)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hSigma.det_pos.ne'), Matrix.one_mul]

/-- Exact repaired conditional MLE distribution:
$\hat{\phi}_{\mathrm{mle}} \mid a \sim \mathcal{N}(\phi_*, \sigma^2 \Sigma_{S,p}^{-1})$. -/
theorem mlePhi_map_eq_multivariateGaussian {Θ ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hSigma : (globalSigma S p LOp a).PosDef) (φ_star : EuclideanSpace ℝ ι)
    (eps : ℕ → ℕ → Ω → EuclideanSpace ℝ ι) (σ : ℝ)
    (heps_law : ∀ s ∈ Finset.Icc 1 S, ∀ j ∈ Finset.Icc 1 (p s),
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ)
    (heps_indep : iIndepFun
      (fun sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1)) ↦ eps sj.1.1 sj.2.1) μ) :
    μ.map (fun ω ↦ federatedPerCduUpdate S p LOp a
        (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j ω)) =
      multivariateGaussian φ_star (σ ^ 2 • (globalSigma S p LOp a)⁻¹) := by
  let K := Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1))
  let M : ↥(Finset.Icc 1 S) → Matrix ι ι ℝ := fun s ↦ (globalSigma S p LOp a)⁻¹ * (LOp (a s.1))ᵀ
  let Z : K → Ω → EuclideanSpace ℝ ι := fun sj ω ↦ (M sj.1).toEuclideanLin (eps sj.1.1 sj.2.1 ω)
  let W : Ω → EuclideanSpace ℝ ι := fun ω ↦ ∑ sj : K, Z sj ω
  have hnoise_psd : (σ ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hcov_psd : (σ ^ 2 • (globalSigma S p LOp a)⁻¹).PosSemidef :=
    hSigma.inv.posSemidef.smul (sq_nonneg σ)
  have hZ_law : ∀ sj : K,
      HasLaw (Z sj) (multivariateGaussian 0 (σ ^ 2 • (M sj.1 * (M sj.1)ᵀ))) μ := fun sj ↦ by
    have hlaw_e := heps_law sj.1.1 sj.1.2 sj.2.1 sj.2.2
    refine ⟨(M sj.1).toEuclideanLin.toContinuousLinearMap.measurable.comp_aemeasurable
      hlaw_e.aemeasurable, ?_⟩
    rw [show Z sj = (fun x ↦ (M sj.1).toEuclideanLin x + 0) ∘ eps sj.1.1 sj.2.1 from by
      ext ω i; simp [Z], ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hlaw_e.aemeasurable,
      hlaw_e.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hnoise_psd (M sj.1) 0]
    simp
  have hZ_gauss : ∀ sj : K, HasGaussianLaw (Z sj) μ := fun sj ↦ (hZ_law sj).hasGaussianLaw
  have hZ_indep : iIndepFun Z μ := heps_indep.comp (fun sj x ↦ (M sj.1).toEuclideanLin x)
    fun sj ↦ (M sj.1).toEuclideanLin.toContinuousLinearMap.measurable
  have hW_gauss : HasGaussianLaw W μ := hZ_indep.hasGaussianLaw_fun_sum hZ_gauss
  have hW_map : μ.map W = multivariateGaussian 0 (σ ^ 2 • (globalSigma S p LOp a)⁻¹) := by
    have : IsGaussian (μ.map W) := hW_gauss.isGaussian_map
    refine ProbabilityTheory.IsGaussian.ext ?_ ?_
    · rw [integral_id_multivariateGaussian',
        integral_map hW_gauss.aemeasurable aestronglyMeasurable_id]
      simp only [id_eq, W, integral_finsetSum Finset.univ fun sj _ ↦ (hZ_gauss sj).integrable]
      exact Finset.sum_eq_zero fun sj _ ↦
        TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (hZ_law sj)
    · ext x y
      rw [covarianceBilin_multivariateGaussian hcov_psd,
        TauCeti.covarianceBilin_eq_covMatrix (μ.map W) IsGaussian.memLp_two_id]
      have hcov_eq : TauCeti.covMatrix (μ.map W) = σ ^ 2 • (globalSigma S p LOp a)⁻¹ := by
        ext i j
        have hcoord : ∀ sj : K, ∀ k : ι, MemLp (fun ω ↦ Z sj ω k) 2 μ := fun sj k ↦
          (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' (hZ_gauss sj).memLp_two
        have hsum_eq : ∀ k : ι, (fun ω ↦ W ω k) = fun ω ↦ ∑ sj : K, Z sj ω k := fun k ↦ by
          ext ω; simp [W]
        have hzero : ∀ sj tk : K, sj ≠ tk → cov[fun ω ↦ Z sj ω i, fun ω ↦ Z tk ω j; μ] = 0 :=
          fun sj tk hneq ↦ ((hZ_indep.indepFun hneq).comp
            (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).measurable
            (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).measurable).covariance_eq_zero
              (hcoord sj i) (hcoord tk j)
        have hterm : ∀ sj : K, cov[fun ω ↦ Z sj ω i, fun ω ↦ Z sj ω j; μ] =
            (σ ^ 2 • (M sj.1 * (M sj.1)ᵀ)) i j := fun sj ↦ by
          rw [← covariance_map_fun (Z := Z sj) (μ := μ)
            (X := fun z : EuclideanSpace ℝ ι ↦ z i) (Y := fun z : EuclideanSpace ℝ ι ↦ z j)
            (by fun_prop) (by fun_prop) (hZ_law sj).aemeasurable, (hZ_law sj).map_eq]
          exact covariance_eval_multivariateGaussian
            (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.smul_mul] using
              hnoise_psd.mul_mul_conjTranspose_same (M sj.1)) i j
        have hsum_cov : cov[fun ω ↦ W ω i, fun ω ↦ W ω j; μ] =
            σ ^ 2 * (globalSigma S p LOp a)⁻¹ i j := by
          rw [hsum_eq i, hsum_eq j, covariance_fun_sum_fun_sum (fun sj ↦ hcoord sj i)
            (fun tk ↦ hcoord tk j), Finset.sum_congr rfl fun sj _ ↦ Finset.sum_eq_single sj
            (fun tk _ hneq ↦ hzero sj tk hneq.symm) fun hmem ↦ absurd (Finset.mem_univ sj) hmem,
            Finset.sum_congr rfl fun sj _ ↦ hterm sj,
            Finset.sum_congr rfl fun sj _ ↦ by rw [Matrix.smul_apply, smul_eq_mul],
            ← Finset.mul_sum, ← Matrix.sum_apply]
          exact congrArg (σ ^ 2 * ·)
            (congrFun (congrFun (sum_inv_gram_inv_eq_inv S p LOp a hSigma) i) j)
        rw [TauCeti.covMatrix_apply,
          covariance_map_fun (by fun_prop) (by fun_prop) hW_gauss.aemeasurable, hsum_cov,
          Matrix.smul_apply, smul_eq_mul]
      rw [hcov_eq]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmle_eq : (fun ω ↦ federatedPerCduUpdate S p LOp a
        (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j ω)) =
      (fun z ↦ φ_star + (1 : ℝ) • z) ∘ W := by
    ext ω i
    have hW_eq : W ω = ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ).toEuclideanLin (eps s j ω) := by
      dsimp [W, Z, M]; rw [Fintype.sum_sigma]; dsimp only
      rw [← Finset.sum_coe_sort (Finset.Icc 1 S)]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_coe_sort (Finset.Icc 1 (p s.1))
        fun j ↦ ((globalSigma S p LOp a)⁻¹ * (LOp (a s.1))ᵀ).toEuclideanLin (eps s.1 j ω)
    rw [Function.comp_apply, one_smul, hW_eq,
      ← federatedPerCduUpdate_sub_eq S p LOp a hSigma φ_star (fun s j ↦ eps s j ω), add_sub_cancel]
  rw [hmle_eq, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hW_gauss.aemeasurable, hW_map,
    TauCeti.Probability.map_add_smul_multivariateGaussian 0 hcov_psd φ_star 1]
  simp

private lemma aemeasurable_fun_sum {Ω E κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] (s : Finset κ) (f : κ → Ω → E)
    (hf : ∀ k ∈ s, AEMeasurable (f k) μ) : AEMeasurable (fun ω ↦ ∑ k ∈ s, f k ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aemeasurable_const]
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Conditional $L^2$ mean squared error formula:
`∫ ω, ‖mlePhi ω - φ_star‖ ^ 2 ∂μ = σ ^ 2 * (globalSigma S p LOp a)⁻¹.trace`. -/
theorem mlePhi_integral_norm_sub_sq {Θ ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (S : ℕ) (p : ℕ → ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hSigma : (globalSigma S p LOp a).PosDef) (φ_star : EuclideanSpace ℝ ι)
    (eps : ℕ → ℕ → Ω → EuclideanSpace ℝ ι) (σ : ℝ)
    (heps_law : ∀ s ∈ Finset.Icc 1 S, ∀ j ∈ Finset.Icc 1 (p s),
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ)
    (heps_indep : iIndepFun
      (fun sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1)) ↦ eps sj.1.1 sj.2.1) μ) :
    let mlePhi : Ω → EuclideanSpace ℝ ι := fun ω ↦ federatedPerCduUpdate S p LOp a
      (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j ω)
    ∫ ω, ‖mlePhi ω - φ_star‖ ^ 2 ∂μ = σ ^ 2 * (globalSigma S p LOp a)⁻¹.trace := by
  intro mlePhi
  have hm_meas : AEMeasurable mlePhi μ := by
    rw [show mlePhi = fun ω ↦ φ_star + ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s),
        ((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ).toEuclideanLin (eps s j ω) from funext fun ω ↦
      (eq_add_of_sub_eq (federatedPerCduUpdate_sub_eq S p LOp a hSigma φ_star
        (fun s j ↦ eps s j ω))).trans (add_comm _ _)]
    exact aemeasurable_const.add (aemeasurable_fun_sum _ _ fun s hs ↦ aemeasurable_fun_sum _ _
      fun j hj ↦ (((globalSigma S p LOp a)⁻¹ * (LOp (a s))ᵀ).toEuclideanLin.toContinuousLinearMap
        ).measurable.comp_aemeasurable (heps_law s hs j hj).aemeasurable)
  rw [← integral_map hm_meas (by fun_prop : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ ι ↦ ‖x - φ_star‖ ^ 2) _),
    mlePhi_map_eq_multivariateGaussian S p LOp a hSigma φ_star eps σ heps_law heps_indep,
    TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _
      IsGaussian.memLp_two_id φ_star,
    integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian _
      (hSigma.inv.posSemidef.smul (sq_nonneg σ))]
  simp [Matrix.trace_smul, smul_eq_mul]

/-- Conditional $L^2$ MSE bound in terms of `(normalizedSigma_isHermitian p LOp a S).minEigenvalue`
and `totalObsCount p S`. -/
theorem mlePhi_integral_norm_sub_sq_le_normalized {Θ ι Ω : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : ℕ} {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C)
    (hS : 1 ≤ S) (LOp : Θ → Matrix ι ι ℝ) (a : ℕ → Θ)
    (hnorm_pos : 0 < (normalizedSigma_isHermitian p LOp a S).minEigenvalue)
    (φ_star : EuclideanSpace ℝ ι) (eps : ℕ → ℕ → Ω → EuclideanSpace ℝ ι) (σ : ℝ)
    (heps_law : ∀ s ∈ Finset.Icc 1 S, ∀ j ∈ Finset.Icc 1 (p s),
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ)
    (heps_indep : iIndepFun
      (fun sj : Σ s : ↥(Finset.Icc 1 S), ↥(Finset.Icc 1 (p s.1)) ↦ eps sj.1.1 sj.2.1) μ) :
    let mlePhi : Ω → EuclideanSpace ℝ ι := fun ω ↦ federatedPerCduUpdate S p LOp a
      (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j ω)
    ∫ ω, ‖mlePhi ω - φ_star‖ ^ 2 ∂μ ≤ σ ^ 2 * (Fintype.card ι : ℝ) /
      ((normalizedSigma_isHermitian p LOp a S).minEigenvalue *
        (totalObsCount p S : ℝ)) := by
  intro mlePhi
  have ⟨hnorm_pd, hglob_pd, _⟩ :=
    posDef_globalSigma_of_minEigenvalue_normalizedSigma_pos hp hS LOp a hnorm_pos
  have htot_pos : (0 : ℝ) < (totalObsCount p S : ℝ) := by exact_mod_cast totalObsCount_pos hp hS
  have hinv_eq : (globalSigma S p LOp a)⁻¹ =
      (totalObsCount p S : ℝ)⁻¹ • (normalizedSigma p LOp a S)⁻¹ := by
    rw [globalSigma_eq_smul_normalizedSigma hp hS LOp a]; refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ htot_pos.ne', one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hnorm_pd.det_pos.ne')]
  have htr : (globalSigma S p LOp a)⁻¹.trace ≤ (totalObsCount p S : ℝ)⁻¹ *
      ((Fintype.card ι : ℝ) / (normalizedSigma_isHermitian p LOp a S).minEigenvalue) := by
    rw [hinv_eq, Matrix.trace_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (trace_inv_le_card_div_minEigenvalue_of_posDef hnorm_pd)
      (inv_nonneg.mpr htot_pos.le)
  rw [mlePhi_integral_norm_sub_sq S p LOp a hglob_pd φ_star eps σ heps_law heps_indep]
  exact (mul_le_mul_of_nonneg_left htr (sq_nonneg σ)).trans_eq (by ring)

/-- Erratum counterexample to `theorem:convergence` and `theorem:convergence1`:
for `σ = 2, L = P = S = 1, p 1 = 1, LOp _ = 1`, all standing assumptions hold yet the MLE
variance is `4 ≠ 1`, so $\hat{\phi}_{\mathrm{mle}} \nsim \mathcal{N}(\phi_*, \Sigma_{S,p}^{-1})$. -/
theorem not_theorem_convergence_sigma_sq_one :
    let ι := Fin 1 × Fin 1
    let p : ℕ → ℕ := fun _ ↦ 1
    let LOp : Unit → Matrix ι ι ℝ := fun _ ↦ 1
    let a : ℕ → Unit := fun _ ↦ ()
    let φ_star : EuclideanSpace ℝ ι := 0
    let ν_eps : Measure (EuclideanSpace ℝ ι) :=
      multivariateGaussian (0 : EuclideanSpace ℝ ι) ((2 : ℝ) ^ 2 • (1 : Matrix ι ι ℝ))
    let μ : Measure ((ℕ × ℕ) → EuclideanSpace ℝ ι) := Measure.infinitePi fun _ ↦ ν_eps
    let eps : ℕ → ℕ → ((ℕ × ℕ) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun s j ω ↦ ω (s, j)
    let mlePhi : ((ℕ × ℕ) → EuclideanSpace ℝ ι) → EuclideanSpace ℝ ι := fun ω ↦
      federatedPerCduUpdate 1 p LOp a (fun s j ↦ (LOp (a s)).toEuclideanLin φ_star + eps s j ω)
    IsStructureLaw (Measure.dirac ()) LOp ∧ BoundedObsCounts p 1 ∧
      (globalSigma 1 p LOp a).PosDef ∧ (∀ s j, HasLaw (eps s j) ν_eps μ) ∧
      iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ ∧
      μ.map mlePhi = multivariateGaussian φ_star ((2 : ℝ) ^ 2 • (globalSigma 1 p LOp a)⁻¹) ∧
      Var[fun ω ↦ mlePhi ω (0, 0); μ] = 4 ∧ (globalSigma 1 p LOp a)⁻¹ (0, 0) (0, 0) = 1 ∧
      μ.map mlePhi ≠ multivariateGaussian φ_star (globalSigma 1 p LOp a)⁻¹ := by
  intro ι p LOp a φ_star ν_eps μ eps mlePhi
  have h1inv : (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hSigma_one : globalSigma 1 p LOp a = 1 := by
    rw [globalSigma_def]; simp [Finset.Icc_self, clientSigma_def, p, gramAt_def, LOp]
  have hSigma_pd : (globalSigma 1 p LOp a).PosDef := by rw [hSigma_one]; exact Matrix.PosDef.one
  have hLaw_eps : ∀ s j, HasLaw (eps s j) ν_eps μ := fun s j ↦
    ⟨(measurable_pi_apply (s, j)).aemeasurable, Measure.infinitePi_map_eval _ (s, j)⟩
  have hIndep_eps : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hmap_mle := mlePhi_map_eq_multivariateGaussian 1 p LOp a hSigma_pd φ_star eps 2
    (fun s _ j _ ↦ hLaw_eps s j) (hIndep_eps.precomp (inj_sigma_Icc 1 p))
  have hmle_eq : mlePhi = eps 1 1 := by
    ext ω i; have h0 : φ_star = 0 := rfl
    have hsub := federatedPerCduUpdate_sub_eq 1 p LOp a hSigma_pd φ_star (fun s j ↦ eps s j ω)
    rw [h0] at hsub; simp only [sub_zero, hSigma_one, h1inv, one_mul, Finset.Icc_self,
      Finset.sum_singleton, p, LOp, Matrix.transpose_one, toEuclideanLin_one_apply] at hsub
    rw [show mlePhi ω = federatedPerCduUpdate 1 p LOp a (fun s j ↦ 0 + eps s j ω) by
      dsimp only [mlePhi]; simp [h0], hsub]
  have hmeas : AEMeasurable mlePhi μ := by rw [hmle_eq]; exact (hLaw_eps 1 1).aemeasurable
  have hvm := variance_map
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) (0, 0)).measurable.aemeasurable :
      AEMeasurable (fun x : EuclideanSpace ℝ ι ↦ x (0, 0)) (μ.map mlePhi)) hmeas
  rw [Function.comp_def] at hvm
  have hvar : Var[fun ω ↦ mlePhi ω (0, 0); μ] = 4 := by
    rw [← hvm, hmap_mle, hSigma_one, h1inv,
      variance_eval_multivariateGaussian (Matrix.PosSemidef.one.smul (by norm_num))]; norm_num
  have hStruct : IsStructureLaw (Measure.dirac ()) LOp := by
    refine isStructureLaw_iff.mpr ⟨inferInstance, fun _ _ ↦ integrable_dirac eNorm_lt_top, ?_⟩
    rw [show expectedGram (Measure.dirac ()) LOp = 1 from by
      ext i j; simp [expectedGram_apply, LOp, Matrix.one_apply, eq_comm]]
    exact Matrix.PosDef.one
  refine ⟨hStruct, boundedObsCounts_iff.mpr fun _ _ ↦ ⟨le_rfl, by simp [p]⟩, hSigma_pd, hLaw_eps,
    hIndep_eps, hmap_mle, hvar, by rw [hSigma_one, h1inv]; simp, fun heq ↦ ?_⟩
  rw [← hvm, heq, hSigma_one, h1inv,
    variance_eval_multivariateGaussian Matrix.PosSemidef.one] at hvar
  norm_num at hvar

end ConditionalLawAndMSE

/-! ### 4. Product-Space Asymptotic Theorems (`theorem:convergence` and `theorem:convergence1`) -/

section MainConvergenceTheorems

private lemma measurable_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  classical
  rw [show (Inv.inv : Matrix ι ι ℝ → Matrix ι ι ℝ) = fun A ↦ A.det⁻¹ • A.adjugate from
    funext fun A ↦ if h : IsUnit A.det then by
      rw [Matrix.nonsing_inv_apply A h, Units.val_inv_eq_inv_val, h.unit_spec]
    else by
      rw [Matrix.nonsing_inv_apply_not_isUnit A h,
        show A.det = 0 by simpa [isUnit_iff_ne_zero] using h, inv_zero, zero_smul]]
  exact (Continuous.matrix_det continuous_id).measurable.inv.smul
    (Continuous.matrix_adjugate continuous_id).measurable

private lemma aemeasurable_toEuclideanLin_comp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {A : Ω → Matrix ι ι ℝ} {x : Ω → EuclideanSpace ℝ ι}
    (hA : AEMeasurable A μ) (hx : AEMeasurable x μ) :
    AEMeasurable (fun ω ↦ (A ω).toEuclideanLin (x ω)) μ := by
  rw [show (fun ω ↦ (A ω).toEuclideanLin (x ω)) =
      WithLp.toLp 2 ∘ fun ω i ↦ ∑ j : ι, A ω i j * (x ω).ofLp j from by
    ext ω i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]]
  refine (WithLp.measurable_toLp 2 (ι → ℝ)).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun i ↦ aemeasurable_fun_sum Finset.univ _ fun j _ ↦ ?_)
  exact (Matrix.measurable_apply.comp_aemeasurable hA).mul
    (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (ι → ℝ))).comp_aemeasurable hx)

private lemma aemeasurable_globalSigma_of {Ω Θ ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (p : ℕ → ℕ) (S : ℕ) (LOp : Θ → Matrix ι ι ℝ) (a : Ω → ℕ → Θ)
    (hL : ∀ s ∈ Finset.Icc 1 S, AEMeasurable (fun ω ↦ LOp (a ω s)) μ) :
    AEMeasurable (fun ω ↦ globalSigma S p LOp (a ω)) μ := by
  rw [show (fun ω ↦ globalSigma S p LOp (a ω)) = Matrix.of ∘ fun ω i j ↦
      ∑ s ∈ Finset.Icc 1 S, (p s : ℝ) * ((LOp (a ω s))ᵀ * LOp (a ω s)) i j from by
    ext ω i j
    simp only [Function.comp_apply, Matrix.of_apply, globalSigma_def, Matrix.sum_apply,
      clientSigma_def, Matrix.smul_apply, smul_eq_mul, gramAt_def]]
  refine (Matrix.measurable_of ι ι ℝ).comp_aemeasurable (aemeasurable_pi_iff.mpr fun i ↦
    aemeasurable_pi_iff.mpr fun j ↦ aemeasurable_fun_sum _ _ fun s hs ↦ ?_)
  exact ((Matrix.measurable_apply.comp ((Continuous.matrix_transpose continuous_id).mul
    continuous_id).measurable).comp_aemeasurable (hL s hs)).const_mul (p s : ℝ)

private lemma aemeasurable_mlePhi_of {Ω Θ ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} (p : ℕ → ℕ) (S : ℕ) (LOp : Θ → Matrix ι ι ℝ)
    (a : Ω → ℕ → Θ) (φ_star : EuclideanSpace ℝ ι) (E : ℕ → ℕ → Ω → EuclideanSpace ℝ ι)
    (hL : ∀ s ∈ Finset.Icc 1 S, AEMeasurable (fun ω ↦ LOp (a ω s)) μ)
    (hE : ∀ s ∈ Finset.Icc 1 S, ∀ j ∈ Finset.Icc 1 (p s), AEMeasurable (E s j) μ) :
    AEMeasurable (fun ω ↦ federatedPerCduUpdate S p LOp (a ω)
      (fun s j ↦ (LOp (a ω s)).toEuclideanLin φ_star + E s j ω)) μ := by
  have hphi : AEMeasurable (fun ω ↦ globalPhi S p LOp (a ω)
      (fun s j ↦ (LOp (a ω s)).toEuclideanLin φ_star + E s j ω)) μ := by
    rw [show (fun ω ↦ globalPhi S p LOp (a ω)
          (fun s j ↦ (LOp (a ω s)).toEuclideanLin φ_star + E s j ω)) =
        fun ω ↦ ∑ s ∈ Finset.Icc 1 S, ∑ j ∈ Finset.Icc 1 (p s), (LOp (a ω s))ᵀ.toEuclideanLin
          ((LOp (a ω s)).toEuclideanLin φ_star + E s j ω) from funext fun ω ↦ by
      rw [globalPhi_def]; exact Finset.sum_congr rfl fun s _ ↦ clientPhi_def _ _ _ _ s]
    exact aemeasurable_fun_sum _ _ fun s hs ↦ aemeasurable_fun_sum _ _ fun j hj ↦
      aemeasurable_toEuclideanLin_comp
        ((Continuous.matrix_transpose continuous_id).measurable.comp_aemeasurable (hL s hs))
        ((aemeasurable_toEuclideanLin_comp (hL s hs) aemeasurable_const).add (hE s hs j hj))
  exact (aemeasurable_toEuclideanLin_comp (measurable_matrix_inv.comp_aemeasurable
    (aemeasurable_globalSigma_of p S LOp a hL)) hphi).congr
    (ae_of_all _ fun ω ↦ (federatedPerCduUpdate_def _ _ _ _ _).symm)

private lemma aemeasurable_minEigenvalue_normalizedSigma {Ω_A Θ ι : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Θ] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ_A : Measure Ω_A} {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω_A → Θ}
    (p : ℕ → ℕ) (S : ℕ) (hLOp : AEMeasurable LOp ν) (ha : ∀ s, 1 ≤ s → HasLaw (a s) ν μ_A) :
    AEMeasurable (fun ω₁ ↦
      (normalizedSigma_isHermitian p LOp (fun s ↦ a s ω₁) S).minEigenvalue) μ_A := by
  have hnorm : AEMeasurable (fun ω₁ ↦ normalizedSigma p LOp (fun s ↦ a s ω₁) S) μ_A := by
    rw [show (fun ω₁ ↦ normalizedSigma p LOp (fun s ↦ a s ω₁) S) =
        fun ω₁ ↦ (totalObsCount p S : ℝ)⁻¹ • globalSigma S p LOp (fun s ↦ a s ω₁) from
      funext fun ω₁ ↦ normalizedSigma_def _ _ _ _]
    refine (aemeasurable_globalSigma_of p S LOp (fun ω₁ s ↦ a s ω₁) fun s hs ↦ by
      have hha := ha s (Finset.mem_Icc.mp hs).1
      exact (by rwa [hha.map_eq] : AEMeasurable LOp (μ_A.map (a s))).comp_aemeasurable
        hha.aemeasurable).const_smul (totalObsCount p S : ℝ)⁻¹
  let idx : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let g : Ω_A → {A : Matrix ι ι ℝ // A.IsHermitian} := Set.codRestrict
    (fun ω₁ ↦ normalizedSigma p LOp (fun s ↦ a s ω₁) S) {A : Matrix ι ι ℝ | A.IsHermitian}
    (fun ω₁ ↦ normalizedSigma_isHermitian p LOp (fun s ↦ a s ω₁) S)
  rw [show (fun ω₁ ↦ (normalizedSigma_isHermitian p LOp (fun s ↦ a s ω₁) S).minEigenvalue) =
      (fun v : Fin (Fintype.card ι) → ℝ ↦ v idx) ∘
        (fun A : {A : Matrix ι ι ℝ // A.IsHermitian} ↦ A.2.eigenvalues₀) ∘ g from by
    ext ω₁; simp [Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last, g, idx]]
  exact ((measurable_pi_apply idx).comp Matrix.measurable_eigenvalues₀).comp_aemeasurable
    hnorm.subtype_mk

private lemma slice_integrable_and_bound {Ω_E Θ ι : Type*} [MeasurableSpace Ω_E]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ_E : Measure Ω_E} [IsProbabilityMeasure μ_E]
    {S : ℕ} {p : ℕ → ℕ} {C : ℝ} (hp : BoundedObsCounts p C) (hS : 1 ≤ S)
    (LOp : Θ → Matrix ι ι ℝ) (a₁ : ℕ → Θ) (φ_star : EuclideanSpace ℝ ι)
    (eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ ι) (σ ρ : ℝ) (hρ_pos : 0 < ρ)
    (heps_law : ∀ s j, 1 ≤ s → 1 ≤ j →
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E)
    (heps_indep : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E) :
    let mlePhi : Ω_E → EuclideanSpace ℝ ι := fun ω₂ ↦ federatedPerCduUpdate S p LOp a₁
      (fun s j ↦ (LOp (a₁ s)).toEuclideanLin φ_star + eps s j ω₂)
    let lam := (normalizedSigma_isHermitian p LOp a₁ S).minEigenvalue
    let D : ℝ := Set.indicator {x : ℝ | ρ / 2 ≤ x} (fun _ ↦ (1 : ℝ)) lam
    Integrable (fun ω₂ ↦
      ‖(ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi ω₂ - φ_star)‖ ^ (2 : ℝ) * D) μ_E ∧
    ∫ ω₂, ‖(ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi ω₂ - φ_star)‖ ^ (2 : ℝ) * D ∂μ_E ≤
      2 * ρ * σ ^ 2 * (Fintype.card ι : ℝ) := by
  intro mlePhi lam D; simp only [Real.rpow_two]
  by_cases hmem : ρ / 2 ≤ lam
  · dsimp only [D]; rw [Set.indicator_of_mem hmem]; simp_rw [mul_one]
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by positivity) hmem
    have hpd := posDef_globalSigma_of_minEigenvalue_normalizedSigma_pos hp hS LOp a₁ hlam_pos
    have hlaw_e : ∀ s ∈ Finset.Icc 1 S, ∀ j ∈ Finset.Icc 1 (p s),
        HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E :=
      fun s hs j hj ↦ heps_law s j (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hj).1
    have hgauss : HasGaussianLaw mlePhi μ_E := (⟨aemeasurable_mlePhi_of p S LOp (fun _ ↦ a₁)
      φ_star eps (fun _ _ ↦ aemeasurable_const) fun s hs j hj ↦ (hlaw_e s hs j hj).aemeasurable,
      mlePhi_map_eq_multivariateGaussian S p LOp a₁ hpd.2.1 φ_star eps σ hlaw_e
        (heps_indep.precomp (inj_sigma_Icc S p))⟩ : HasLaw mlePhi
      (multivariateGaussian φ_star (σ ^ 2 • (globalSigma S p LOp a₁)⁻¹)) μ_E).hasGaussianLaw
    have hmem2 : MemLp (fun ω₂ ↦ (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi ω₂ - φ_star))
        2 μ_E := (hgauss.memLp_two.sub (memLp_const φ_star)).const_smul
      (ρ * Real.sqrt (totalObsCount p S : ℝ))
    have hscale : (fun ω₂ ↦ ‖(ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi ω₂ - φ_star)‖ ^ 2) =
        fun ω₂ ↦ (ρ ^ 2 * (totalObsCount p S : ℝ)) * ‖mlePhi ω₂ - φ_star‖ ^ 2 := funext fun ω₂ ↦ by
      simp only [norm_smul, Real.norm_of_nonneg (mul_nonneg hρ_pos.le (Real.sqrt_nonneg _)),
        mul_pow, Real.sq_sqrt (Nat.cast_nonneg (totalObsCount p S))]
    have hmse := mlePhi_integral_norm_sub_sq_le_normalized hp hS LOp a₁ hlam_pos φ_star eps σ
      hlaw_e (heps_indep.precomp (inj_sigma_Icc S p))
    refine ⟨(memLp_two_iff_integrable_sq_norm hmem2.aestronglyMeasurable).mp hmem2, ?_⟩
    rw [hscale, integral_const_mul]
    calc (ρ ^ 2 * (totalObsCount p S : ℝ)) * ∫ ω₂, ‖mlePhi ω₂ - φ_star‖ ^ 2 ∂μ_E
        ≤ (ρ ^ 2 * (totalObsCount p S : ℝ)) * (σ ^ 2 * (Fintype.card ι : ℝ) /
            (lam * (totalObsCount p S : ℝ))) := mul_le_mul_of_nonneg_left hmse (by positivity)
      _ = (ρ ^ 2 * σ ^ 2 * (Fintype.card ι : ℝ)) / lam := by
          have htot : (0 : ℝ) < totalObsCount p S := by exact_mod_cast totalObsCount_pos hp hS
          field_simp [htot.ne', hlam_pos.ne']
      _ ≤ (ρ ^ 2 * σ ^ 2 * (Fintype.card ι : ℝ)) / (ρ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmem
      _ = 2 * ρ * σ ^ 2 * (Fintype.card ι : ℝ) := by field_simp [hρ_pos.ne']
  · dsimp only [D]; rw [Set.indicator_of_notMem hmem]; simp_rw [mul_zero]
    exact ⟨integrable_zero _ _ _, by simp only [integral_zero]; positivity⟩

private lemma isTightFamily_scaled_mlePhi {Ω_A Ω_E Θ ι : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_E] [MeasurableSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ_A : Measure Ω_A} {μ_E : Measure Ω_E} [IsProbabilityMeasure μ_A] [IsProbabilityMeasure μ_E]
    {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω_A → Θ} {p : ℕ → ℕ} {C : ℝ}
    (hL : IsStructureLaw ν LOp) (hLOp : AEMeasurable LOp ν)
    (hindep_a : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ_A)
    (hident_a : ∀ s, 1 ≤ s → HasLaw (a s) ν μ_A) (hp : BoundedObsCounts p C)
    (φ_star : EuclideanSpace ℝ ι) (eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ ι) (σ : ℝ)
    (heps_law : ∀ s j, 1 ≤ s → 1 ≤ j →
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E)
    (heps_indep : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E) :
    let ρ : ℝ := (expectedGram_isHermitian ν LOp).minEigenvalue
    IsTightFamily (μ_A.prod μ_E) atTop (fun S (ω : Ω_A × Ω_E) ↦
      (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (federatedPerCduUpdate S p LOp (fun s ↦ a s ω.1)
        (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2) - φ_star)) := by
  intro ρ
  have hinv := theorem_convergence_invertible hL hindep_a hident_a hp
  have hρ_pos : 0 < ρ := hinv.1
  let X : ℕ → Ω_A × Ω_E → EuclideanSpace ℝ ι := fun S ω ↦
    (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (federatedPerCduUpdate S p LOp (fun s ↦ a s ω.1)
      (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2) - φ_star)
  let lamMin : ℕ → Ω_A → ℝ := fun S ω₁ ↦
    (normalizedSigma_isHermitian p LOp (fun s ↦ a s ω₁) S).minEigenvalue
  let D_A : ℕ → Ω_A → ℝ := fun S ω₁ ↦
    Set.indicator {x : ℝ | ρ / 2 ≤ x} (fun _ ↦ (1 : ℝ)) (lamMin S ω₁)
  let D : ℕ → Ω_A × Ω_E → ℝ := fun S ω ↦ D_A S ω.1
  have hlam_meas : ∀ S, AEMeasurable (lamMin S) μ_A := fun S ↦
    aemeasurable_minEigenvalue_normalizedSigma p S hLOp hident_a
  have hDA_meas : ∀ S, AEMeasurable (D_A S) μ_A := fun S ↦ (measurable_const.indicator
    (measurableSet_le measurable_const measurable_id)).comp_aemeasurable (hlam_meas S)
  have hD_one : TendstoInMeasure (μ_A.prod μ_E) D atTop (fun _ ↦ (1 : ℝ)) := by
    have hlam_im : TendstoInMeasure μ_A lamMin atTop (fun _ ↦ ρ) :=
      tendstoInMeasure_of_tendsto_ae (fun S ↦ (hlam_meas S).aestronglyMeasurable)
        (hinv.2.mono fun _ hω ↦ hω.2.1)
    rw [tendstoInMeasure_iff_dist]; intro η hη
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendstoInMeasure_iff_dist.mp hlam_im) (ρ / 2) (by positivity)) (fun _ ↦ bot_le) fun S ↦ ?_
    have hsub : {ω : Ω_A × Ω_E | η ≤ dist (D S ω) 1} ⊆
        Prod.fst ⁻¹' {ω₁ | ρ / 2 ≤ dist (lamMin S ω₁) ρ} := fun ⟨ω₁, ω₂⟩ hω ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hω ⊢
      by_cases hmem : ρ / 2 ≤ lamMin S ω₁
      · simp [D, D_A, hmem] at hω; linarith
      · simp only [not_le] at hmem; rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    exact (measure_mono hsub).trans_eq
      (by rw [← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one])
  have hf_meas : ∀ S, AEStronglyMeasurable (fun ω ↦ ‖X S ω‖ ^ (2 : ℝ) * D S ω) (μ_A.prod μ_E) :=
    fun S ↦ by
      have hm_prod : AEMeasurable (fun ω : Ω_A × Ω_E ↦ federatedPerCduUpdate S p LOp
          (fun s ↦ a s ω.1) (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2))
          (μ_A.prod μ_E) := aemeasurable_mlePhi_of p S LOp (fun (ω : Ω_A × Ω_E) s ↦ a s ω.1)
        φ_star (fun s j (ω : Ω_A × Ω_E) ↦ eps s j ω.2)
        (fun s hs ↦ by
          have hha := hident_a s (Finset.mem_Icc.mp hs).1
          exact ((by rwa [hha.map_eq] : AEMeasurable LOp (μ_A.map (a s))).comp_aemeasurable
            hha.aemeasurable).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
        (fun s hs j hj ↦ (heps_law s j (Finset.mem_Icc.mp hs).1
          (Finset.mem_Icc.mp hj).1).aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      exact (((((by fun_prop : Continuous (fun x : EuclideanSpace ℝ ι ↦
          (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (x - φ_star))).measurable.comp_aemeasurable
            hm_prod).norm).pow_const (2 : ℝ)).mul ((hDA_meas S).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst)).aestronglyMeasurable
  have hslice := fun S (hS : 1 ≤ S) (ω₁ : Ω_A) ↦ slice_integrable_and_bound hp hS LOp
    (fun s ↦ a s ω₁) φ_star eps σ ρ hρ_pos heps_law heps_indep
  have hnn : ∀ S ω₁ ω₂, 0 ≤ ‖X S (ω₁, ω₂)‖ ^ (2 : ℝ) * D S (ω₁, ω₂) := fun _ _ _ ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have h_int : ∀ᶠ S in atTop,
      Integrable (fun ω ↦ ‖X S ω‖ ^ (2 : ℝ) * D S ω) (μ_A.prod μ_E) :=
    eventually_ge_atTop 1 |>.mono fun S hS ↦ (integrable_prod_iff (hf_meas S)).mpr
      ⟨ae_of_all _ fun ω₁ ↦ (hslice S hS ω₁).1, by
        simp_rw [Real.norm_of_nonneg (hnn S _ _)]
        exact Integrable.of_bound (hf_meas S).integral_prod_right'
          (2 * ρ * σ ^ 2 * (Fintype.card ι : ℝ)) (ae_of_all _ fun ω₁ ↦ by
            rw [Real.norm_of_nonneg (integral_nonneg (hnn S ω₁))]; exact (hslice S hS ω₁).2)⟩
  refine isTightFamily_of_tendstoInMeasure_one_integral_rpow_mul (Eventually.of_forall fun S ↦
      ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) hD_one
    (by norm_num : (0 : ℝ) < 2) h_int ⟨2 * ρ * σ ^ 2 * (Fintype.card ι : ℝ), ?_⟩
  filter_upwards [eventually_ge_atTop 1, h_int] with S hS hint_S
  rw [integral_prod _ hint_S]
  exact (integral_mono_of_nonneg (ae_of_all _ fun ω₁ ↦ integral_nonneg (hnn S ω₁))
    (integrable_const _) (ae_of_all _ fun ω₁ ↦ (hslice S hS ω₁).2)).trans_eq (by simp)

/-- **Theorem 2 (`\label{theorem:convergence}`, Appendix A.2.3 of `arXiv:2503.07687v1`)**:
almost-sure eventual invertibility of $\Sigma_{S,p}$, conditional MLE characterization and repaired
Gaussian law $\mathcal{N}(\phi_*, \sigma^2 \Sigma_{S,p}^{-1})$, tightness at scale
$\rho \sqrt{\sum_{s=1}^S p_s}$ ($\mathcal{O}_P(1 / (\rho \sqrt{\sum_{s=1}^S p_s}))$), and
convergence in probability to $\phi_*$. -/
theorem theorem_convergence {Ω_A Ω_E Θ ι : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_E] [MeasurableSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ_A : Measure Ω_A} {μ_E : Measure Ω_E} [IsProbabilityMeasure μ_A] [IsProbabilityMeasure μ_E]
    {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω_A → Θ} {p : ℕ → ℕ} {C : ℝ}
    (hL : IsStructureLaw ν LOp) (hLOp : AEMeasurable LOp ν)
    (hindep_a : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ_A)
    (hident_a : ∀ s, 1 ≤ s → HasLaw (a s) ν μ_A) (hp : BoundedObsCounts p C)
    (φ_star : EuclideanSpace ℝ ι) (eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (heps_law : ∀ s j, 1 ≤ s → 1 ≤ j →
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E)
    (heps_indep : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E) :
    let ρ : ℝ := (expectedGram_isHermitian ν LOp).minEigenvalue
    let mlePhi : ℕ → Ω_A × Ω_E → EuclideanSpace ℝ ι := fun S ω ↦
      federatedPerCduUpdate S p LOp (fun s ↦ a s ω.1)
        (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2)
    0 < ρ ∧ (∀ᵐ ω₁ ∂μ_A,
      Tendsto (fun S ↦ (normalizedSigma_isHermitian p LOp (fun s ↦ a s ω₁) S).minEigenvalue)
        atTop (𝓝 ρ) ∧
      ∃ S_tilde ≥ 1, ∀ S ≥ S_tilde, (globalSigma S p LOp (fun s ↦ a s ω₁)).PosDef ∧
        IsUnit (globalSigma S p LOp (fun s ↦ a s ω₁))) ∧
      (∀ (ω₁ : Ω_A) (S : ℕ), (globalSigma S p LOp (fun s ↦ a s ω₁)).PosDef →
        (∀ ω₂ phi, IsMinOn (negLogLik S p LOp (fun s ↦ a s ω₁)
          (fun s j ↦ (LOp (a s ω₁)).toEuclideanLin φ_star + eps s j ω₂) σ) Set.univ phi ↔
            phi = mlePhi S (ω₁, ω₂)) ∧
        μ_E.map (fun ω₂ ↦ mlePhi S (ω₁, ω₂)) =
          multivariateGaussian φ_star (σ ^ 2 • (globalSigma S p LOp (fun s ↦ a s ω₁))⁻¹)) ∧
      IsTightFamily (μ_A.prod μ_E) atTop
        (fun S ω ↦ (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi S ω - φ_star)) ∧
      TendstoInMeasure (μ_A.prod μ_E) (fun S ω ↦ mlePhi S ω - φ_star) atTop 0 ∧
      TendstoInMeasure (μ_A.prod μ_E) mlePhi atTop (fun _ ↦ φ_star) := by
  intro ρ mlePhi
  have hinv := theorem_convergence_invertible hL hindep_a hident_a hp
  have hρ_pos : 0 < ρ := hinv.1
  have htight := isTightFamily_scaled_mlePhi hL hLOp hindep_a hident_a hp φ_star eps σ
    heps_law heps_indep
  have htend_diff : TendstoInMeasure (μ_A.prod μ_E) (fun S ω ↦ mlePhi S ω - φ_star) atTop 0 := by
    have hsm := htight.tendstoInMeasure_smul_zero (Tendsto.inv_tendsto_atTop
      ((Real.tendsto_sqrt_atTop.comp (tendsto_totalObsCount hp)).const_mul_atTop hρ_pos))
    rw [tendstoInMeasure_iff_norm] at hsm ⊢
    refine fun η hη ↦ (hsm η hη).congr' (eventually_ge_atTop 1 |>.mono fun S hS ↦ ?_)
    have hden_ne : ρ * Real.sqrt (totalObsCount p S : ℝ) ≠ 0 := mul_ne_zero hρ_pos.ne'
      (Real.sqrt_pos.mpr (by exact_mod_cast totalObsCount_pos hp hS)).ne'
    refine congrArg (μ_A.prod μ_E) (Set.ext fun ω ↦ ?_)
    change η ≤ ‖(ρ * Real.sqrt (totalObsCount p S : ℝ))⁻¹ •
      (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi S ω - φ_star) -
      (0 : EuclideanSpace ℝ ι)‖ ↔ η ≤ ‖mlePhi S ω - φ_star - (0 : EuclideanSpace ℝ ι)‖
    rw [smul_smul, inv_mul_cancel₀ hden_ne, one_smul]
  have htend_phi : TendstoInMeasure (μ_A.prod μ_E) mlePhi atTop (fun _ ↦ φ_star) :=
    tendstoInMeasure_iff_norm.mpr fun η hη ↦ by
      simpa only [Pi.zero_apply, sub_zero] using tendstoInMeasure_iff_norm.mp htend_diff η hη
  refine ⟨hρ_pos, hinv.2.mono (fun _ h ↦ h.2), fun ω₁ S hSigma ↦ ⟨fun ω₂ phi ↦
    negLogLik_isMinOn_iff S p LOp (fun s ↦ a s ω₁) _ hσ hSigma phi,
    mlePhi_map_eq_multivariateGaussian S p LOp (fun s ↦ a s ω₁) hSigma φ_star eps σ
      (fun s hs j hj ↦ heps_law s j (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hj).1)
      (heps_indep.precomp (inj_sigma_Icc S p))⟩, htight, htend_diff, htend_phi⟩

/-- **Theorem 1 (`\label{theorem:convergence1}`, Section 2.5 of `arXiv:2503.07687v1`)**:
main-text version of `theorem_convergence`. -/
theorem theorem_convergence1 {Ω_A Ω_E Θ ι : Type*}
    [MeasurableSpace Ω_A] [MeasurableSpace Ω_E] [MeasurableSpace Θ]
    [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {μ_A : Measure Ω_A} {μ_E : Measure Ω_E} [IsProbabilityMeasure μ_A] [IsProbabilityMeasure μ_E]
    {ν : Measure Θ} {LOp : Θ → Matrix ι ι ℝ} {a : ℕ → Ω_A → Θ} {p : ℕ → ℕ} {C : ℝ}
    (hL : IsStructureLaw ν LOp) (hLOp : AEMeasurable LOp ν)
    (hindep_a : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ_A)
    (hident_a : ∀ s, 1 ≤ s → HasLaw (a s) ν μ_A) (hp : BoundedObsCounts p C)
    (φ_star : EuclideanSpace ℝ ι) (eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (heps_law : ∀ s j, 1 ≤ s → 1 ≤ j →
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E)
    (heps_indep : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E) :
    let ρ : ℝ := (expectedGram_isHermitian ν LOp).minEigenvalue
    let mlePhi : ℕ → Ω_A × Ω_E → EuclideanSpace ℝ ι := fun S ω ↦
      federatedPerCduUpdate S p LOp (fun s ↦ a s ω.1)
        (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2)
    0 < ρ ∧ (∀ᵐ ω₁ ∂μ_A, ∃ S_tilde ≥ 1, ∀ S ≥ S_tilde,
      (globalSigma S p LOp (fun s ↦ a s ω₁)).PosDef ∧
      IsUnit (globalSigma S p LOp (fun s ↦ a s ω₁)) ∧
      μ_E.map (fun ω₂ ↦ mlePhi S (ω₁, ω₂)) =
        multivariateGaussian φ_star (σ ^ 2 • (globalSigma S p LOp (fun s ↦ a s ω₁))⁻¹)) ∧
      IsTightFamily (μ_A.prod μ_E) atTop
        (fun S ω ↦ (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi S ω - φ_star)) ∧
      TendstoInMeasure (μ_A.prod μ_E) mlePhi atTop (fun _ ↦ φ_star) := by
  have hmain := theorem_convergence hL hLOp hindep_a hident_a hp φ_star eps hσ heps_law heps_indep
  refine ⟨hmain.1, ?_, hmain.2.2.2.1, hmain.2.2.2.2.2⟩
  filter_upwards [hmain.2.1] with ω₁ ⟨_, S_tilde, hS_tilde⟩
  exact ⟨S_tilde, hS_tilde.1, fun S hS ↦
    ⟨(hS_tilde.2 S hS).1, (hS_tilde.2 S hS).2, (hmain.2.2.1 ω₁ S (hS_tilde.2 S hS).1).2⟩⟩

end MainConvergenceTheorems

/-! ### 5. Joint Non-Vacuity Witness -/

section JointNonVacuityWitness

/-- Joint non-vacuity witness for `theorem_convergence` on a non-degenerate time-warping +
bounded alternating counts + Gaussian noise setup (`L = 2`, `P = 1`, `D = 1`, `W = 1`,
`p s = 1 + (s % 2)`, `C = 2`, `σ = 1 / 2`). -/
theorem convergence_timeWarp_nonVacuity_witness :
    let a₁ : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ (9 / 10 : ℝ)
    let ν : Measure (Fin 1 → Fin 1 → ℝ) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac a₁
    let p : ℕ → ℕ := fun s ↦ 1 + s % 2
    let σ : ℝ := 1 / 2
    let φ_star : EuclideanSpace ℝ (Fin 2 × Fin 1) :=
      WithLp.toLp 2 fun lp : Fin 2 × Fin 1 ↦ if lp.1 = 0 then 1 else 2
    ∃ (σ_w : ℝ), 0 < σ_w ∧
      let LOp : (Fin 1 → Fin 1 → ℝ) → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
        fun a ↦ warpMatrix 2 (warpFunc a) σ_w 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
      ∃ (Ω_A Ω_E : Type) (_ : MeasurableSpace Ω_A) (_ : MeasurableSpace Ω_E)
        (μ_A : Measure Ω_A) (μ_E : Measure Ω_E) (_ : IsProbabilityMeasure μ_A)
        (_ : IsProbabilityMeasure μ_E) (a : ℕ → Ω_A → (Fin 1 → Fin 1 → ℝ))
        (eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ (Fin 2 × Fin 1)),
        IsStructureLaw ν LOp ∧ AEMeasurable LOp ν ∧ BoundedObsCounts p 2 ∧
        (∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ_A) ∧
        (∀ s, 1 ≤ s → HasLaw (a s) ν μ_A) ∧
        (∀ s j, 1 ≤ s → 1 ≤ j → HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E) ∧
        iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E ∧ 0 < σ ∧
        let ρ : ℝ := (expectedGram_isHermitian ν LOp).minEigenvalue
        let mlePhi : ℕ → Ω_A × Ω_E → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun S ω ↦
          federatedPerCduUpdate S p LOp (fun s ↦ a s ω.1)
            (fun s j ↦ (LOp (a s ω.1)).toEuclideanLin φ_star + eps s j ω.2)
        0 < ρ ∧ IsTightFamily (μ_A.prod μ_E) atTop
          (fun S ω ↦ (ρ * Real.sqrt (totalObsCount p S : ℝ)) • (mlePhi S ω - φ_star)) ∧
        TendstoInMeasure (μ_A.prod μ_E) mlePhi atTop (fun _ ↦ φ_star) := by
  intro a₁ ν p σ φ_star
  obtain ⟨hν_prob, hν_theta, hν_cell, _⟩ := warp_eq27_first_ineq_counterexample
  have : IsProbabilityMeasure ν := hν_prob
  obtain ⟨σ₀, hσ₀_pos, hlaw_all⟩ :=
    lemma_app_assumptions_timeWarp_eq4 (P := 1) Nat.zero_lt_two Nat.zero_lt_one ν hν_theta hν_cell
  let σ_w : ℝ := σ₀ / 2
  have hσw_mem : σ_w ∈ Set.Ioo (0 : ℝ) σ₀ := ⟨by dsimp [σ_w]; positivity, by dsimp [σ_w]; linarith⟩
  let LOp : (Fin 1 → Fin 1 → ℝ) → Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    fun a ↦ warpMatrix 2 (warpFunc a) σ_w 1 ⊗ₖ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hL : IsStructureLaw ν LOp := (hlaw_all σ_w hσw_mem).2
  have hLOp_cont : Continuous LOp := continuous_pi fun lp₁ ↦ continuous_pi fun lp₂ ↦ by
    simp only [LOp]
    exact ((continuous_apply lp₂.1).comp ((continuous_apply lp₁.1).comp
      (continuous_warpMatrix (D := 1) (W := 1) Nat.zero_lt_two σ_w 1))).mul continuous_const
  have hp : BoundedObsCounts p 2 := boundedObsCounts_iff.mpr fun s _ ↦ ⟨by dsimp [p]; omega,
    by exact_mod_cast (by have := Nat.mod_lt s Nat.zero_lt_two; dsimp [p]; omega : p s ≤ 2)⟩
  let Ω_A := ℕ → (Fin 1 → Fin 1 → ℝ); let μ_A : Measure Ω_A := Measure.infinitePi fun _ ↦ ν
  let a : ℕ → Ω_A → (Fin 1 → Fin 1 → ℝ) := fun s ω₁ ↦ ω₁ s
  let Ω_E := (ℕ × ℕ) → EuclideanSpace ℝ (Fin 2 × Fin 1)
  let μ_E : Measure Ω_E := Measure.infinitePi fun _ ↦ multivariateGaussian 0 (σ ^ 2 • 1)
  let eps : ℕ → ℕ → Ω_E → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun s j ω₂ ↦ ω₂ (s, j)
  have hindep_a : ∀ s t, 1 ≤ s → 1 ≤ t → s ≠ t → IndepFun (a s) (a t) μ_A := fun s t _ _ hst ↦
    (iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun hst
  have hident_a : ∀ s, 1 ≤ s → HasLaw (a s) ν μ_A := fun s _ ↦
    ⟨(measurable_pi_apply s).aemeasurable, Measure.infinitePi_map_eval _ s⟩
  have heps_law : ∀ s j, 1 ≤ s → 1 ≤ j →
      HasLaw (eps s j) (multivariateGaussian 0 (σ ^ 2 • 1)) μ_E := fun s j _ _ ↦
    ⟨(measurable_pi_apply (s, j)).aemeasurable, Measure.infinitePi_map_eval _ (s, j)⟩
  have heps_indep : iIndepFun (fun sj : ℕ × ℕ ↦ eps sj.1 sj.2) μ_E :=
    iIndepFun_infinitePi (X := fun _ x ↦ x) fun _ ↦ measurable_id
  have hconv := theorem_convergence hL hLOp_cont.measurable.aemeasurable hindep_a hident_a hp
    φ_star eps (by norm_num : 0 < σ) heps_law heps_indep
  exact ⟨σ_w, hσw_mem.1, Ω_A, Ω_E, inferInstance, inferInstance, μ_A, μ_E, inferInstance,
    inferInstance, a, eps, hL, hLOp_cont.measurable.aemeasurable, hp, hindep_a, hident_a,
    heps_law, heps_indep, by norm_num, hconv.1, hconv.2.2.2.1, hconv.2.2.2.2.2⟩

end JointNonVacuityWitness

end Papers.arxiv_2503_07687
