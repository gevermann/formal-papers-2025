module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Jirak, Alois Kneip, Alexander
   Meister, Mario Pahl, "Nonparametric local polynomial regression for functional covariates",
   arXiv:2504.05819, https://arxiv.org/abs/2504.05819. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05819.GaussianCovariance
public import Papers.arxiv_2504_05819.PopDesignMatrix
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Concrete $L^2([0, 1])$ Gaussian Regression Design for Section 3 and Section 4 Witnesses

This module constructs an explicit i.i.d. Karhunen–Loève Gaussian functional regression design on
`L2UnitInterval` ($L^2([0, 1])$) with eigenvalues
$\lambda_j = \frac{1}{64}\exp(-(j + 1)^{20})$ and independent standard normal noise
$\varepsilon_j \sim \mathcal{N}(0, 1)$, verifying all design, moment, conditional-expectation,
small-ball, exponential-covariance-tail, and population-Gram positive-definiteness conditions
uniformly across all $J, K \ge 1$.

## Main declarations

* `Papers.arxiv_2504_05819.witnessLam`: eigenvalues $\lambda_j = \frac{1}{64}\exp(-(j+1)^{20})$
  with `witnessLam_pos`, `witnessLam_summable`, `tsum_witnessLam_le`,
  `witnessLam_exp_tail_summable`, and `tsum_witnessLam_exp_tail_le`.
* `Papers.arxiv_2504_05819.WitnessSpace`, `witnessMeasure`, `witnessCovariate`, `witnessX`,
  `witnessEps`: concrete i.i.d. covariate and independent noise probability space.
* `Papers.arxiv_2504_05819.witness_smallBall_prob_ge`: $3 / 4 \le P[X_1 \in \mathcal{N}(0, 1/2)]$.
* `Papers.arxiv_2504_05819.witness_popDesignMatrix_posDef`: positive definiteness of
  `popDesignMatrix` for all $J \ge 1$ and $K \ge 1$ at $\delta = 1/2$.
* `Papers.arxiv_2504_05819.measurePreserving_flip_witnessMeasure`: sign-flip symmetry
  $(\omega_X, \omega_\varepsilon) \mapsto (\omega_X, -\omega_\varepsilon)$ preserving
  `witnessMeasure`.

## Source correspondence

* Section 3 (`main.tex`, lines 191–220, 267–277) & Section 4 (`main.tex`, lines 287–323):
  non-vacuity design realization on $L^2([0, 1])$.
-/

public section

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Topology BigOperators Finset ENNReal NNReal
  Matrix

namespace Papers.arxiv_2504_05819

section Eigenvalues

/-- Concrete super-exponentially decaying eigenvalues
$\lambda_j = \frac{1}{64} \exp(-(j + 1)^{20})$ supporting $\gamma = 20$ in Section 4. -/
def witnessLam (j : ℕ) : ℝ :=
  (1 / 64 : ℝ) * Real.exp (-((j + 1 : ℝ) ^ (20 : ℕ)))

/-- Definitional unfolding of `witnessLam`. -/
theorem witnessLam_def (j : ℕ) :
    witnessLam j = (1 / 64 : ℝ) * Real.exp (-((j + 1 : ℝ) ^ (20 : ℕ))) := by
  rfl

/-- Positivity of `witnessLam j`. -/
theorem witnessLam_pos (j : ℕ) : 0 < witnessLam j := by
  rw [witnessLam_def]
  positivity

private theorem witnessLam_le (j : ℕ) :
    witnessLam j ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
  rw [witnessLam_def]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : (j : ℝ) + 1 ≤ ((j + 1 : ℝ) ^ (20 : ℕ)) :=
    le_self_pow₀ hj1 (by decide : (20 : ℕ) ≠ 0)
  have hexp_le : Real.exp (-((j + 1 : ℝ) ^ (20 : ℕ))) ≤ Real.exp (-((j : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_pow : Real.exp (-((j : ℝ) + 1)) = (Real.exp (-1 : ℝ)) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h2
  have hpow_le : (Real.exp (-1 : ℝ)) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le he1 (j + 1)
  have h1 : Real.exp (-((j + 1 : ℝ) ^ (20 : ℕ))) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
    hexp_le.trans (hexp_pow ▸ hpow_le)
  exact mul_le_mul_of_nonneg_left h1 (by norm_num)

private theorem summable_scaled_half :
    Summable fun j : ℕ ↦ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) := by
  have h0 : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ((h0.mul_left (1 / 2 : ℝ)).mul_left (1 / 64 : ℝ)).congr fun j ↦ by
    rw [pow_succ]; ring

/-- Summability of `witnessLam`. -/
theorem witnessLam_summable : Summable witnessLam :=
  Summable.of_nonneg_of_le (fun j ↦ (witnessLam_pos j).le) witnessLam_le summable_scaled_half

/-- Upper bound $\sum_{j=0}^\infty \lambda_j \le 1 / 64$. -/
theorem tsum_witnessLam_le : ∑' j : ℕ, witnessLam j ≤ 1 / 64 := by
  have htsum_eq : ∑' j : ℕ, (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (j + 1) = 1 / 64 := by
    have hs : (fun j : ℕ ↦ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ (j + 1)) =
        fun j : ℕ ↦ ((1 / 64 : ℝ) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := by
      ext j; rw [pow_succ]; ring
    rw [hs, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact (witnessLam_summable.tsum_le_tsum witnessLam_le summable_scaled_half).trans_eq htsum_eq

private theorem witnessLam_exp_term_le (j : ℕ) :
    Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessLam j ≤
      (1 / 64 : ℝ) * (2 / 3 : ℝ) ^ (j + 1) := by
  have h20 : ((j + 1 : ℝ) ^ (20 : ℝ)) = ((j + 1 : ℝ) ^ (20 : ℕ)) := Real.rpow_natCast _ 20
  rw [witnessLam_def, h20]
  have hprod : Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℕ))) *
      ((1 / 64 : ℝ) * Real.exp (-((j + 1 : ℝ) ^ (20 : ℕ)))) =
      (1 / 64 : ℝ) * Real.exp (-(1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℕ))) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  rw [hprod]
  have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hpow : (j : ℝ) + 1 ≤ ((j + 1 : ℝ) ^ (20 : ℕ)) :=
    le_self_pow₀ hj1 (by decide : (20 : ℕ) ≠ 0)
  have hexp_le :
      Real.exp (-(1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℕ))) ≤
        Real.exp (-(1 / 2 : ℝ) * ((j : ℝ) + 1)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hexp_pow :
      Real.exp (-(1 / 2 : ℝ) * ((j : ℝ) + 1)) = (Real.exp (-1 / 2 : ℝ)) ^ (j + 1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he_half : Real.exp (-1 / 2 : ℝ) ≤ 2 / 3 := by
    have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
  have hpow_le : (Real.exp (-1 / 2 : ℝ)) ^ (j + 1) ≤ (2 / 3 : ℝ) ^ (j + 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le he_half (j + 1)
  exact mul_le_mul_of_nonneg_left (hexp_le.trans (hexp_pow ▸ hpow_le)) (by norm_num)

private theorem summable_scaled_two_thirds :
    Summable fun j : ℕ ↦ (1 / 64 : ℝ) * (2 / 3 : ℝ) ^ (j + 1) := by
  have h0 : Summable fun j : ℕ ↦ (2 / 3 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact ((h0.mul_left (2 / 3 : ℝ)).mul_left (1 / 64 : ℝ)).congr fun j ↦ by
    rw [pow_succ]; ring

/-- Summability of the Section 4 exponentially weighted eigenvalue series with
$C_{\Gamma,1} = 1/2$ and $\gamma = 20$. -/
theorem witnessLam_exp_tail_summable :
    Summable fun j : ℕ ↦ Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessLam j :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Real.exp_pos _).le (witnessLam_pos j).le)
    witnessLam_exp_term_le summable_scaled_two_thirds

/-- Upper bound $\sum_{j=0}^\infty \exp(\frac{1}{2}(j + 1)^{20}) \lambda_j \le 1 / 32$. -/
theorem tsum_witnessLam_exp_tail_le :
    ∑' j : ℕ, Real.exp ((1 / 2 : ℝ) * ((j + 1 : ℝ) ^ (20 : ℝ))) * witnessLam j ≤ 1 / 32 := by
  have htsum_eq : ∑' j : ℕ, (1 / 64 : ℝ) * (2 / 3 : ℝ) ^ (j + 1) = 1 / 32 := by
    have hs : (fun j : ℕ ↦ (1 / 64 : ℝ) * (2 / 3 : ℝ) ^ (j + 1)) =
        fun j : ℕ ↦ ((1 / 64 : ℝ) * (2 / 3 : ℝ)) * (2 / 3 : ℝ) ^ j := by
      ext j; rw [pow_succ]; ring
    rw [hs, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  exact (witnessLam_exp_tail_summable.tsum_le_tsum witnessLam_exp_term_le
    summable_scaled_two_thirds).trans_eq htsum_eq

end Eigenvalues

section ProductSpace

/-- Single-draw sample space for the concrete $L^2([0, 1])$ Gaussian covariate. -/
@[expose] def WitnessOmega1 : Type :=
  (mkL2GaussianCovariate (0 : L2UnitInterval) witnessLam_pos witnessLam_summable).fst

instance instMeasurableSpaceWitnessOmega1 : MeasurableSpace WitnessOmega1 :=
  (mkL2GaussianCovariate (0 : L2UnitInterval) witnessLam_pos witnessLam_summable).snd.fst

private def witnessP1 : Measure WitnessOmega1 :=
  (mkL2GaussianCovariate (0 : L2UnitInterval) witnessLam_pos witnessLam_summable).snd.snd.fst

private local instance instIsProbabilityMeasureWitnessP1 : IsProbabilityMeasure witnessP1 :=
  (mkL2GaussianCovariate (0 : L2UnitInterval) witnessLam_pos witnessLam_summable).snd.snd.snd.fst

private def witnessBaseCov : GaussianCovariateData witnessP1 l2UnitIntervalBasis :=
  (mkL2GaussianCovariate (0 : L2UnitInterval) witnessLam_pos
    witnessLam_summable).snd.snd.snd.snd

private theorem witnessBaseCov_y : witnessBaseCov.y = 0 :=
  mkL2GaussianCovariate_y (0 : L2UnitInterval) witnessLam_pos witnessLam_summable

private theorem witnessBaseCov_lam : witnessBaseCov.lam = witnessLam :=
  mkL2GaussianCovariate_lam (0 : L2UnitInterval) witnessLam_pos witnessLam_summable

/-- Joint sample space carrying an i.i.d. sequence of Gaussian functional covariates in
`L2UnitInterval` and an independent i.i.d. sequence of standard normal regression errors. -/
abbrev WitnessSpace : Type := (ℕ → WitnessOmega1) × (ℕ → ℝ)

private def witnessXMeasure : Measure (ℕ → WitnessOmega1) :=
  Measure.infinitePi fun _ : ℕ ↦ witnessP1

private local instance instIsProbabilityMeasureWitnessXMeasure :
    IsProbabilityMeasure witnessXMeasure := by
  dsimp only [witnessXMeasure]
  infer_instance

private def witnessEpsMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1

private local instance instIsProbabilityMeasureWitnessEpsMeasure :
    IsProbabilityMeasure witnessEpsMeasure := by
  dsimp only [witnessEpsMeasure]
  infer_instance

/-- Joint probability measure `witnessXMeasure.prod witnessEpsMeasure` on `WitnessSpace`. -/
def witnessMeasure : Measure WitnessSpace :=
  witnessXMeasure.prod witnessEpsMeasure

instance instIsProbabilityMeasureWitnessMeasure : IsProbabilityMeasure witnessMeasure := by
  dsimp only [witnessMeasure]
  infer_instance

private lemma measurePreserving_coordX (i : ℕ) :
    MeasurePreserving (fun ω : WitnessSpace ↦ ω.1 i) witnessMeasure witnessP1 := by
  have hm : Measurable (fun ω : WitnessSpace ↦ ω.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, ?_⟩
  have hcomp : (fun ω : WitnessSpace ↦ ω.1 i) = (fun f : ℕ → WitnessOmega1 ↦ f i) ∘ Prod.fst :=
    rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_fst]
  have hfst : Measure.map Prod.fst witnessMeasure = witnessXMeasure := by
    dsimp only [witnessMeasure]
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [hfst]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ witnessP1) i

private lemma measurePreserving_coordEps (i : ℕ) :
    MeasurePreserving (fun ω : WitnessSpace ↦ ω.2 i) witnessMeasure
      (ProbabilityTheory.gaussianReal 0 1) := by
  have hm : Measurable (fun ω : WitnessSpace ↦ ω.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm, ?_⟩
  have hcomp : (fun ω : WitnessSpace ↦ ω.2 i) = (fun f : ℕ → ℝ ↦ f i) ∘ Prod.snd := rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_apply i) measurable_snd]
  have hsnd : Measure.map Prod.snd witnessMeasure = witnessEpsMeasure := by
    dsimp only [witnessMeasure]
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [hsnd]
  exact Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) i

private lemma measurePreserving_fst :
    MeasurePreserving (Prod.fst : WitnessSpace → ℕ → WitnessOmega1) witnessMeasure
      witnessXMeasure := by
  refine ⟨measurable_fst, ?_⟩
  dsimp only [witnessMeasure]
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private lemma measurePreserving_snd :
    MeasurePreserving (Prod.snd : WitnessSpace → ℕ → ℝ) witnessMeasure witnessEpsMeasure := by
  refine ⟨measurable_snd, ?_⟩
  dsimp only [witnessMeasure]
  rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma indepFun_comp_measurePreserving {Ω₁ Ω₂ β₁ β₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁] [IsFiniteMeasure P₂]
    {g : Ω₁ → Ω₂} (hg : MeasurePreserving g P₁ P₂)
    {f₁ : Ω₂ → β₁} {f₂ : Ω₂ → β₂} (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hind : IndepFun f₁ f₂ P₂) :
    IndepFun (f₁ ∘ g) (f₂ ∘ g) P₁ := by
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf₁.comp hg.measurable).aemeasurable
    (hf₂.comp hg.measurable).aemeasurable]
  have h1 : P₁.map (fun ω ↦ (f₁ (g ω), f₂ (g ω))) = P₂.map (fun ω ↦ (f₁ ω, f₂ ω)) := by
    have hcomp : (fun ω ↦ (f₁ (g ω), f₂ (g ω))) = (fun ω ↦ (f₁ ω, f₂ ω)) ∘ g := rfl
    rw [hcomp, ← Measure.map_map (hf₁.prodMk hf₂) hg.measurable, hg.map_eq]
  have h2 : P₁.map (f₁ ∘ g) = P₂.map f₁ := by
    rw [← Measure.map_map hf₁ hg.measurable, hg.map_eq]
  have h3 : P₁.map (f₂ ∘ g) = P₂.map f₂ := by
    rw [← Measure.map_map hf₂ hg.measurable, hg.map_eq]
  simp only [Function.comp_def] at h2 h3 ⊢
  rw [h1, h2, h3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf₁.aemeasurable hf₂.aemeasurable).mp hind

/-- Centered Gaussian functional covariate $X_1$ lifted onto `WitnessSpace` at index `0`. -/
def witnessCovariate : GaussianCovariateData witnessMeasure l2UnitIntervalBasis where
  y := 0
  lam := witnessLam
  lam_pos := witnessLam_pos
  lam_summable := witnessLam_summable
  eta j ω := witnessBaseCov.eta j (ω.1 0)
  eta_measurable j := (witnessBaseCov.eta_measurable j).comp (measurePreserving_coordX 0).measurable
  eta_law j := by
    have hmeas : Measurable (fun ω : WitnessSpace ↦ witnessBaseCov.eta j (ω.1 0)) :=
      (witnessBaseCov.eta_measurable j).comp (measurePreserving_coordX 0).measurable
    refine ⟨hmeas.aemeasurable, ?_⟩
    have hcomp : (fun ω : WitnessSpace ↦ witnessBaseCov.eta j (ω.1 0)) =
        witnessBaseCov.eta j ∘ (fun ω : WitnessSpace ↦ ω.1 0) := rfl
    rw [hcomp, ← Measure.map_map (witnessBaseCov.eta_measurable j)
      (measurePreserving_coordX 0).measurable, (measurePreserving_coordX 0).map_eq]
    exact (witnessBaseCov.eta_law j).map_eq
  eta_indep := by
    refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := witnessMeasure) fun j ↦
      (witnessBaseCov.eta_measurable j).comp (measurePreserving_coordX 0).measurable).mpr ?_
    have hmap_all :
        witnessMeasure.map (fun ω j ↦ witnessBaseCov.eta j (ω.1 0)) =
          witnessP1.map (fun x j ↦ witnessBaseCov.eta j x) := by
      have hcomp : (fun ω : WitnessSpace ↦ fun j : ℕ ↦ witnessBaseCov.eta j (ω.1 0)) =
          (fun x : WitnessOmega1 ↦ fun j : ℕ ↦ witnessBaseCov.eta j x) ∘
            (fun ω : WitnessSpace ↦ ω.1 0) := rfl
      have hm1 : Measurable (fun x : WitnessOmega1 ↦ fun j : ℕ ↦ witnessBaseCov.eta j x) :=
        measurable_pi_iff.mpr witnessBaseCov.eta_measurable
      rw [hcomp, ← Measure.map_map hm1 (measurePreserving_coordX 0).measurable,
        (measurePreserving_coordX 0).map_eq]
    have hmap_each : ∀ j : ℕ,
        witnessMeasure.map (fun ω ↦ witnessBaseCov.eta j (ω.1 0)) =
          witnessP1.map (witnessBaseCov.eta j) := fun j ↦ by
      have hcomp : (fun ω : WitnessSpace ↦ witnessBaseCov.eta j (ω.1 0)) =
          witnessBaseCov.eta j ∘ (fun ω : WitnessSpace ↦ ω.1 0) := rfl
      rw [hcomp, ← Measure.map_map (witnessBaseCov.eta_measurable j)
        (measurePreserving_coordX 0).measurable, (measurePreserving_coordX 0).map_eq]
    simp only [Function.comp_def, hmap_all, hmap_each]
    exact witnessBaseCov.eta_indep.map_fun_eq_infinitePi_map witnessBaseCov.eta_measurable
  X₁ ω := witnessBaseCov.X₁ (ω.1 0)
  measurable_X₁ := witnessBaseCov.measurable_X₁.comp (measurePreserving_coordX 0).measurable
  coord_eq ω j := by
    have h := witnessBaseCov.coord_eq (ω.1 0) j
    simpa [witnessBaseCov_y, witnessBaseCov_lam] using h

@[simp]
theorem witnessCovariate_y : witnessCovariate.y = 0 := by rfl

@[simp]
theorem witnessCovariate_lam : witnessCovariate.lam = witnessLam := by rfl

/-- The $j$-th i.i.d. covariate sample $X_j$ on `WitnessSpace`. -/
def witnessX (n : ℕ) (j : Fin n) (ω : WitnessSpace) : L2UnitInterval :=
  witnessBaseCov.X₁ (ω.1 j.val)

/-- The $j$-th i.i.d. standard normal noise $\varepsilon_j$ on `WitnessSpace`. -/
def witnessEps (n : ℕ) (j : Fin n) (ω : WitnessSpace) : ℝ :=
  ω.2 j.val

theorem measurable_witnessX (n : ℕ) (j : Fin n) : Measurable (witnessX n j) :=
  witnessBaseCov.measurable_X₁.comp (measurePreserving_coordX j.val).measurable

theorem measurable_witnessEps (n : ℕ) (j : Fin n) : Measurable (witnessEps n j) :=
  (measurePreserving_coordEps j.val).measurable

theorem witnessX_pair_fst (n : ℕ) (j : Fin n) (f : ℕ → WitnessOmega1) (g₁ g₂ : ℕ → ℝ) :
    witnessX n j (f, g₁) = witnessX n j (f, g₂) := by
  rfl

@[simp]
theorem witnessEps_pair_snd (n : ℕ) (j : Fin n) (f : ℕ → WitnessOmega1) (g : ℕ → ℝ) :
    witnessEps n j (f, g) = g j.val := by
  rfl

theorem identDistrib_witnessX (n : ℕ) (j : Fin n) :
    IdentDistrib (witnessX n j) witnessCovariate.X₁ witnessMeasure witnessMeasure := by
  refine ⟨(measurable_witnessX n j).aemeasurable, witnessCovariate.measurable_X₁.aemeasurable, ?_⟩
  have h1 : witnessMeasure.map (witnessX n j) = witnessP1.map witnessBaseCov.X₁ := by
    have hcomp : witnessX n j = witnessBaseCov.X₁ ∘ (fun ω : WitnessSpace ↦ ω.1 j.val) := rfl
    rw [hcomp, ← Measure.map_map witnessBaseCov.measurable_X₁
      (measurePreserving_coordX j.val).measurable, (measurePreserving_coordX j.val).map_eq]
  have h2 : witnessMeasure.map witnessCovariate.X₁ = witnessP1.map witnessBaseCov.X₁ := by
    have hcomp : witnessCovariate.X₁ = witnessBaseCov.X₁ ∘ (fun ω : WitnessSpace ↦ ω.1 0) := rfl
    rw [hcomp, ← Measure.map_map witnessBaseCov.measurable_X₁
      (measurePreserving_coordX 0).measurable, (measurePreserving_coordX 0).map_eq]
  rw [h1, h2]

theorem pairwise_indepFun_witnessX (n : ℕ) :
    Pairwise fun j j' : Fin n ↦ IndepFun (witnessX n j) (witnessX n j') witnessMeasure := by
  have hind_nat : iIndepFun (fun i : ℕ ↦ fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f i))
      witnessXMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ : ℕ ↦ witnessBaseCov.measurable_X₁
  intro j j' hne
  have hpair :
      IndepFun (fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f j.val))
        (fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f j'.val)) witnessXMeasure :=
    hind_nat.indepFun (Fin.val_injective.ne hne)
  have hmeas1 : Measurable (fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f j.val)) :=
    witnessBaseCov.measurable_X₁.comp (measurable_pi_apply j.val)
  have hmeas2 : Measurable (fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f j'.val)) :=
    witnessBaseCov.measurable_X₁.comp (measurable_pi_apply j'.val)
  exact indepFun_comp_measurePreserving measurePreserving_fst hmeas1 hmeas2 hpair

private lemma indepFun_witnessEps (n : ℕ) :
    iIndepFun (witnessEps n) witnessMeasure := by
  have hind_nat : iIndepFun (fun i : ℕ ↦ fun f : ℕ → ℝ ↦ f i) witnessEpsMeasure :=
    ProbabilityTheory.iIndepFun_infinitePi fun _ : ℕ ↦ measurable_id
  have hind_fin : iIndepFun (fun j : Fin n ↦ fun f : ℕ → ℝ ↦ f j.val) witnessEpsMeasure :=
    hind_nat.precomp Fin.val_injective
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (P := witnessMeasure)
    (measurable_witnessEps n)).mpr ?_
  have hcomp : (fun ω : WitnessSpace ↦ fun j : Fin n ↦ witnessEps n j ω) =
      (fun f : ℕ → ℝ ↦ fun j : Fin n ↦ f j.val) ∘ Prod.snd := rfl
  have hmeas_all : Measurable (fun f : ℕ → ℝ ↦ fun j : Fin n ↦ f j.val) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have hmap_all :
      witnessMeasure.map (fun ω j ↦ witnessEps n j ω) =
        witnessEpsMeasure.map (fun f j ↦ f j.val) := by
    rw [hcomp, ← Measure.map_map hmeas_all measurable_snd, measurePreserving_snd.map_eq]
  have hmap_each : ∀ j : Fin n,
      witnessMeasure.map (witnessEps n j) = witnessEpsMeasure.map (fun f : ℕ → ℝ ↦ f j.val) := by
    intro j
    have hj : witnessEps n j = (fun f : ℕ → ℝ ↦ f j.val) ∘ Prod.snd := rfl
    rw [hj, ← Measure.map_map (measurable_pi_apply j.val) measurable_snd,
      measurePreserving_snd.map_eq]
  simp_rw [hmap_all, hmap_each]
  exact hind_fin.map_fun_eq_infinitePi_map fun j ↦ measurable_pi_apply j.val

theorem integrable_witnessEps_mul (n : ℕ) (j j' : Fin n) :
    Integrable (fun ω ↦ witnessEps n j ω * witnessEps n j' ω) witnessMeasure := by
  have hmemLp : ∀ i : Fin n, MemLp (witnessEps n i) 2 witnessMeasure := fun i ↦
    (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_coordEps i.val)
  exact (hmemLp j).integrable_mul (hmemLp j')

private lemma indep_xSigma_epsSigma (n : ℕ) :
    Indep (MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ) inferInstance)
      (⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval))
      witnessMeasure := by
  have hind_prod :
      (Prod.snd : WitnessSpace → ℕ → ℝ) ⟂ᵢ[witnessMeasure]
        (Prod.fst : WitnessSpace → ℕ → WitnessOmega1) :=
    (ProbabilityTheory.indepFun_prod measurable_id measurable_id).symm
  have hle_fst :
      (⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval)) ≤
        MeasurableSpace.comap (Prod.fst : WitnessSpace → ℕ → WitnessOmega1) inferInstance := by
    refine iSup_le fun i ↦ ?_
    have hcomp :
        witnessX n i = (fun f : ℕ → WitnessOmega1 ↦ witnessBaseCov.X₁ (f i.val)) ∘ Prod.fst := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (witnessBaseCov.measurable_X₁.comp (measurable_pi_apply i.val)).comap_le
  exact indep_of_indep_of_le hind_prod le_rfl hle_fst

private lemma stronglyMeasurable_comap_mul {Ω α : Type*} (g : Ω → α)
    (mα : MeasurableSpace α) (f₁ f₂ : Ω → ℝ)
    (hf₁ : Measurable[MeasurableSpace.comap g mα] f₁)
    (hf₂ : Measurable[MeasurableSpace.comap g mα] f₂) :
    StronglyMeasurable[MeasurableSpace.comap g mα] (fun ω ↦ f₁ ω * f₂ ω) := by
  let _ : MeasurableSpace Ω := MeasurableSpace.comap g mα
  exact (hf₁.mul hf₂).stronglyMeasurable

private lemma stronglyMeasurable_comap_sq {Ω α : Type*} (g : Ω → α)
    (mα : MeasurableSpace α) (f : Ω → ℝ)
    (hf : Measurable[MeasurableSpace.comap g mα] f) :
    StronglyMeasurable[MeasurableSpace.comap g mα] (fun ω ↦ (f ω) ^ 2) := by
  let _ : MeasurableSpace Ω := MeasurableSpace.comap g mα
  exact (hf.pow_const 2).stronglyMeasurable

theorem condExp_witnessEps_mul_eq_zero (n : ℕ) {j j' : Fin n} (hne : j ≠ j') :
    witnessMeasure[fun ω ↦ witnessEps n j ω * witnessEps n j' ω |
      ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval)] =ᵐ[witnessMeasure] 0 := by
  have hmSnd_le :
      MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ)) ≤ Prod.instMeasurableSpace :=
    (measurable_snd : Measurable (Prod.snd : WitnessSpace → ℕ → ℝ)).comap_le
  have hmX_le :
      (⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval)) ≤ Prod.instMeasurableSpace :=
    iSup_le fun i ↦ (measurable_witnessX n i).comap_le
  have h1 :
      Measurable[MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ))] (witnessEps n j) :=
    (measurable_pi_apply j.val).comp (comap_measurable Prod.snd)
  have h2 :
      Measurable[MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ))] (witnessEps n j') :=
    (measurable_pi_apply j'.val).comp (comap_measurable Prod.snd)
  have hf_meas :
      StronglyMeasurable[MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ))]
        (fun ω ↦ witnessEps n j ω * witnessEps n j' ω) :=
    stronglyMeasurable_comap_mul Prod.snd (inferInstance : MeasurableSpace (ℕ → ℝ))
      (witnessEps n j) (witnessEps n j') h1 h2
  have hce := MeasureTheory.condExp_indep_eq hmSnd_le hmX_le hf_meas (indep_xSigma_epsSigma n)
  have hint_zero : ∫ ω, witnessEps n j ω * witnessEps n j' ω ∂witnessMeasure = 0 := by
    have hind : witnessEps n j ⟂ᵢ[witnessMeasure] witnessEps n j' :=
      (indepFun_witnessEps n).indepFun hne
    have hmul_int :
        ∫ ω, witnessEps n j ω * witnessEps n j' ω ∂witnessMeasure =
          (∫ ω, witnessEps n j ω ∂witnessMeasure) *
            (∫ ω, witnessEps n j' ω ∂witnessMeasure) :=
      ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral hind
        (measurable_witnessEps n j).aestronglyMeasurable
        (measurable_witnessEps n j').aestronglyMeasurable
    have hj0 : ∫ ω, witnessEps n j ω ∂witnessMeasure = 0 := by
      have hm : AEMeasurable (fun ω : WitnessSpace ↦ ω.2 j.val) witnessMeasure :=
        (measurePreserving_coordEps j.val).measurable.aemeasurable
      have hid : AEStronglyMeasurable (fun x : ℝ ↦ x)
          (witnessMeasure.map fun ω : WitnessSpace ↦ ω.2 j.val) :=
        measurable_id.aestronglyMeasurable
      have hmap := (integral_map hm hid).symm
      rw [(measurePreserving_coordEps j.val).map_eq, integral_id_gaussianReal] at hmap
      exact hmap
    rw [hmul_int, hj0, zero_mul]
  filter_upwards [hce] with ω hω
  rw [hω, hint_zero]
  rfl

theorem condExp_witnessEps_sq_le_one (n : ℕ) (j : Fin n) :
    witnessMeasure[fun ω ↦ (witnessEps n j ω) ^ 2 |
      ⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval)] ≤ᵐ[witnessMeasure]
      fun _ ↦ (1 : ℝ) ^ 2 := by
  have hmSnd_le :
      MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ)) ≤ Prod.instMeasurableSpace :=
    (measurable_snd : Measurable (Prod.snd : WitnessSpace → ℕ → ℝ)).comap_le
  have hmX_le :
      (⨆ i : Fin n, MeasurableSpace.comap (witnessX n i)
        (inferInstance : MeasurableSpace L2UnitInterval)) ≤ Prod.instMeasurableSpace :=
    iSup_le fun i ↦ (measurable_witnessX n i).comap_le
  have h1 :
      Measurable[MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ))] (witnessEps n j) :=
    (measurable_pi_apply j.val).comp (comap_measurable Prod.snd)
  have hf_meas :
      StronglyMeasurable[MeasurableSpace.comap (Prod.snd : WitnessSpace → ℕ → ℝ)
        (inferInstance : MeasurableSpace (ℕ → ℝ))] (fun ω ↦ (witnessEps n j ω) ^ 2) :=
    stronglyMeasurable_comap_sq Prod.snd (inferInstance : MeasurableSpace (ℕ → ℝ))
      (witnessEps n j) h1
  have hce := MeasureTheory.condExp_indep_eq hmSnd_le hmX_le hf_meas (indep_xSigma_epsSigma n)
  have hint_one : ∫ ω, (witnessEps n j ω) ^ 2 ∂witnessMeasure = 1 := by
    have hmeas_sq : Measurable fun x : ℝ ↦ x ^ 2 := measurable_id.pow_const 2
    have hm : AEMeasurable (fun ω : WitnessSpace ↦ ω.2 j.val) witnessMeasure :=
      (measurePreserving_coordEps j.val).measurable.aemeasurable
    have hmap := (integral_map hm hmeas_sq.aestronglyMeasurable).symm
    rw [(measurePreserving_coordEps j.val).map_eq, integral_sq_gaussianReal_std] at hmap
    exact hmap
  filter_upwards [hce] with ω hω
  rw [hω, hint_one]
  norm_num

/-- Sign flip on the independent Gaussian noise sequence preserves `witnessMeasure`. -/
theorem measurePreserving_flip_witnessMeasure :
    MeasurePreserving (fun ω : WitnessSpace ↦ (ω.1, fun i ↦ -ω.2 i))
      witnessMeasure witnessMeasure := by
  have hneg1 : MeasurePreserving (Neg.neg : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 1) := by
    refine ⟨measurable_neg, ?_⟩
    simpa using (ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1))
  have hneg_seq : MeasurePreserving (fun f : ℕ → ℝ ↦ fun i ↦ -f i)
      witnessEpsMeasure witnessEpsMeasure := by
    have hm_neg : Measurable (fun f : ℕ → ℝ ↦ fun i ↦ -f i) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).neg
    refine ⟨hm_neg, ?_⟩
    have hind : iIndepFun (fun i : ℕ ↦ fun f : ℕ → ℝ ↦ -f i) witnessEpsMeasure := by
      have h0 : iIndepFun (fun i : ℕ ↦ fun f : ℕ → ℝ ↦ f i) witnessEpsMeasure :=
        ProbabilityTheory.iIndepFun_infinitePi fun _ ↦ measurable_id
      exact h0.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
    have hmap_pi :
        witnessEpsMeasure.map (fun f : ℕ → ℝ ↦ fun i ↦ -f i) =
          Measure.infinitePi fun i ↦ witnessEpsMeasure.map (fun f : ℕ → ℝ ↦ -f i) :=
      hind.map_fun_eq_infinitePi_map (fun i ↦ (measurable_pi_apply i).neg)
    rw [hmap_pi]
    have hmap_i : ∀ i : ℕ,
        witnessEpsMeasure.map (fun f : ℕ → ℝ ↦ -f i) = ProbabilityTheory.gaussianReal 0 1 := by
      intro i
      have hcomp : (fun f : ℕ → ℝ ↦ -f i) = Neg.neg ∘ (fun f : ℕ → ℝ ↦ f i) := rfl
      have hmap_mm :
          witnessEpsMeasure.map (Neg.neg ∘ (fun f : ℕ → ℝ ↦ f i)) =
            (witnessEpsMeasure.map (fun f : ℕ → ℝ ↦ f i)).map Neg.neg :=
        (Measure.map_map measurable_neg (measurable_pi_apply i)).symm
      rw [hcomp, hmap_mm]
      dsimp only [witnessEpsMeasure]
      rw [Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ ProbabilityTheory.gaussianReal 0 1) i]
      exact hneg1.map_eq
    simp_rw [hmap_i]
    rfl
  exact (MeasurePreserving.id witnessXMeasure).prod hneg_seq

end ProductSpace

section MomentAndIntegrability

/-- Integrability and second-moment upper bound $\mathbb{E}[\|X_1\|^2] \le 1 / 64$ for
`witnessCovariate`. -/
theorem witness_norm_sq_integral_le :
    Integrable (fun ω ↦ ‖witnessCovariate.X₁ ω - 0‖ ^ 2) witnessMeasure ∧
      ∫ ω, ‖witnessCovariate.X₁ ω - 0‖ ^ 2 ∂witnessMeasure ≤ 1 / 64 := by
  have hlint :
      (∫⁻ ω, ENNReal.ofReal (‖witnessCovariate.X₁ ω - 0‖ ^ 2) ∂witnessMeasure) =
        ENNReal.ofReal (∑' j : ℕ, witnessLam j) := by
    have hfun : (fun ω ↦ ENNReal.ofReal (‖witnessCovariate.X₁ ω - 0‖ ^ 2)) =
        fun ω ↦ ∑' j : ℕ, ENNReal.ofReal (coordSqTerm witnessCovariate 0 j ω) := by
      funext ω
      rw [witnessCovariate.norm_sq_sub_eq_tsum 0 ω,
        ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          (witnessCovariate.summable_coord_sq 0 ω)]
      exact tsum_congr fun j ↦ by simp [coordSqTerm_def]
    rw [hfun, lintegral_tsum fun j ↦
      (measurable_coordSqTerm witnessCovariate 0 j).ennreal_ofReal.aemeasurable]
    have hterm : ∀ j : ℕ,
        (∫⁻ ω, ENNReal.ofReal (coordSqTerm witnessCovariate 0 j ω) ∂witnessMeasure) =
          ENNReal.ofReal (witnessLam j) := by
      intro j
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_coordSqTerm witnessCovariate 0 j)
        (Filter.Eventually.of_forall (coordSqTerm_nonneg witnessCovariate 0 j)),
        integral_coordSqTerm, witnessCovariate_y, witnessCovariate_lam]
      simp
    simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (witnessLam_pos j).le)
      witnessLam_summable]
  have hint : Integrable (fun ω ↦ ‖witnessCovariate.X₁ ω - 0‖ ^ 2) witnessMeasure := by
    refine ⟨((witnessCovariate.measurable_X₁.sub measurable_const).norm.pow_const
      2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _), hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (f := fun ω ↦ ‖witnessCovariate.X₁ ω - 0‖ ^ 2)
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg _)
    ((witnessCovariate.measurable_X₁.sub measurable_const).norm.pow_const 2).aestronglyMeasurable,
    hlint, ENNReal.toReal_ofReal (tsum_nonneg fun j ↦ (witnessLam_pos j).le)]
  exact tsum_witnessLam_le

/-- Small-ball probability lower bound $3 / 4 \le P[X_1 \in \mathcal{N}(0, 1/2)]$ via Markov's
inequality. -/
theorem witness_smallBall_prob_ge :
    3 / 4 ≤ witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) := by
  obtain ⟨hint, hexp⟩ := witness_norm_sq_integral_le
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (‖witnessCovariate.X₁ ω - 0‖)) hint (1 / 4 : ℝ)
  have hcompl_sub :
      (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2))ᶜ ⊆
        {ω | (1 / 4 : ℝ) ≤ ‖witnessCovariate.X₁ ω - 0‖ ^ 2} := by
    intro ω hω
    simp only [mem_compl_iff, mem_preimage, mem_localBall_iff, not_le] at hω
    simp only [mem_ofPred_eq]
    nlinarith [norm_nonneg (witnessCovariate.X₁ ω - 0)]
  have hcompl_le :
      witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2))ᶜ ≤ 1 / 16 := by
    have h1 : (1 / 4 : ℝ) *
        witnessMeasure.real {ω | (1 / 4 : ℝ) ≤ ‖witnessCovariate.X₁ ω - 0‖ ^ 2} ≤ 1 / 64 := by
      rw [Measure.real]
      exact hmarkov.trans hexp
    have h2 : (1 / 4 : ℝ) *
        witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2))ᶜ ≤ 1 / 64 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hcompl_sub) (by norm_num)).trans h1
    linarith
  have hball_meas : MeasurableSet (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) :=
    witnessCovariate.measurable_X₁ (measurableSet_localBall 0 (1 / 2))
  have htot :
      witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2)) +
        witnessMeasure.real (witnessCovariate.X₁ ⁻¹' localBall 0 (1 / 2))ᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hball_meas, probReal_univ]
  linarith

/-- Integrability of local-ball Gram monomial products for `witnessCovariate`. -/
theorem witness_integrable_gram (J K : ℕ) (δ : ℝ) (k k' : multiIndexSet J K) :
    Integrable (fun ω ↦ (localBall (0 : L2UnitInterval) δ).indicator
      (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessCovariate.X₁ ω) k.1 *
        monomialVal 0 l2UnitIntervalBasis J (witnessCovariate.X₁ ω) k'.1)
      (witnessCovariate.X₁ ω)) witnessMeasure :=
  integrable_localBall_monomialVal_mul witnessMeasure 0 l2UnitIntervalBasis J K δ
    witnessCovariate.measurable_X₁ k k'

/-- Integrability of the rank-one outer product $(X_1 - 0) \otimes (X_1 - 0)$ on any local ball. -/
theorem witness_integrableOn_outerProd (δ : ℝ) :
    IntegrableOn (fun ω ↦ outerProdOp (witnessCovariate.X₁ ω - 0) (witnessCovariate.X₁ ω - 0))
      (witnessCovariate.X₁ ⁻¹' localBall 0 δ) witnessMeasure :=
  integrableOn_outerProdOp_localBall witnessMeasure 0 δ
    witnessCovariate.measurable_X₁ l2UnitIntervalBasis

end MomentAndIntegrability

section DesignMatrixPosDef

private lemma exists_eval_ne_zero_in_box :
    ∀ (J : ℕ) (Q : MvPolynomial (Fin J) ℝ) {r : ℝ}, 0 < r → Q ≠ 0 →
      ∃ u : Fin J → ℝ, (∀ l : Fin J, |u l| < r) ∧ MvPolynomial.eval u Q ≠ 0 := by
  intro J
  induction J with
  | zero =>
    intro Q r _ hQ
    refine ⟨Fin.elim0, fun l ↦ Fin.elim0 l, ?_⟩
    intro hzero
    apply hQ
    have hsurj : Function.Surjective (MvPolynomial.C : ℝ → MvPolynomial (Fin 0) ℝ) :=
      MvPolynomial.C_surjective (Fin 0)
    obtain ⟨c, rfl⟩ := hsurj Q
    simp only [MvPolynomial.eval_C] at hzero
    simp [hzero]
  | succ J ih =>
    intro Q r hr hQ
    set P : Polynomial (MvPolynomial (Fin J) ℝ) := MvPolynomial.finSuccEquiv ℝ J Q
    have hP_ne : P ≠ 0 := by
      intro hP0
      apply hQ
      exact (MvPolynomial.finSuccEquiv ℝ J).injective (by simpa [P] using hP0)
    have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
    obtain ⟨u', hu'_box, hu'_ne⟩ := ih P.leadingCoeff hr hlead_ne
    set P₁ : Polynomial ℝ := Polynomial.map (MvPolynomial.eval u') P
    have hP₁_ne : P₁ ≠ 0 := by
      intro h0
      have hc := congr_arg (fun p : Polynomial ℝ ↦ p.coeff P.natDegree) h0
      simp only [P₁, Polynomial.coeff_map, Polynomial.coeff_natDegree,
        Polynomial.coeff_zero] at hc
      exact hu'_ne hc
    let pts : Fin (P₁.natDegree + 1) → ℝ := fun i ↦
      (r / ((P₁.natDegree : ℝ) + 2)) * ((i : ℝ) + 1)
    have hpts_inj : Function.Injective pts := by
      intro i₁ i₂ heq
      have hden_pos : 0 < r / ((P₁.natDegree : ℝ) + 2) := by positivity
      have heq' : ((i₁ : ℝ) + 1) = ((i₂ : ℝ) + 1) := mul_left_cancel₀ hden_pos.ne' heq
      exact Fin.ext (by exact_mod_cast (show (i₁ : ℝ) = (i₂ : ℝ) by linarith))
    let img : Finset ℝ := Finset.image pts (Finset.univ : Finset (Fin (P₁.natDegree + 1)))
    have hcard_img : P₁.roots.toFinset.card < img.card := by
      dsimp only [img]
      rw [Finset.card_image_of_injective Finset.univ hpts_inj, Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_of_le
        ((Multiset.toFinset_card_le P₁.roots).trans (Polynomial.card_roots' P₁))
    obtain ⟨t₀, ht₀_img, ht₀_not_root⟩ :=
      @Finset.exists_mem_notMem_of_card_lt_card ℝ P₁.roots.toFinset img hcard_img
    rw [Finset.mem_image] at ht₀_img
    obtain ⟨i₀, _, rfl⟩ := ht₀_img
    have ht₀_pos : 0 < pts i₀ := by dsimp [pts]; positivity
    have ht₀_lt : pts i₀ < r := by
      dsimp [pts]
      have hi_lt : (i₀ : ℝ) + 1 < (P₁.natDegree : ℝ) + 2 := by
        have : (i₀ : ℝ) < (P₁.natDegree : ℝ) + 1 := by exact_mod_cast i₀.isLt
        linarith
      calc
        (r / ((P₁.natDegree : ℝ) + 2)) * ((i₀ : ℝ) + 1)
          < (r / ((P₁.natDegree : ℝ) + 2)) * ((P₁.natDegree : ℝ) + 2) :=
            mul_lt_mul_of_pos_left hi_lt (by positivity)
        _ = r := div_mul_cancel₀ r (by positivity)
    have ht₀_abs : |pts i₀| < r := by rwa [abs_of_pos ht₀_pos]
    have heval_ne : MvPolynomial.eval (Fin.cons (pts i₀) u') Q ≠ 0 := by
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      change P₁.eval (pts i₀) ≠ 0
      intro hroot
      exact ht₀_not_root (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP₁_ne).mpr hroot))
    refine ⟨Fin.cons (pts i₀) u', Fin.cases ht₀_abs hu'_box, heval_ne⟩

private lemma gaussianReal_std_Icc_pos {a b : ℝ} (hab : a < b) :
    0 < (ProbabilityTheory.gaussianReal 0 1).real (Set.Icc a b) := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ (by norm_num)]
  have hnn : 0 ≤ ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_nonneg measurableSet_Icc fun x _ ↦ ProbabilityTheory.gaussianPDFReal_nonneg _ _ _
  rw [ENNReal.toReal_ofReal hnn]
  set M : ℝ := max (|a|) (|b|)
  set c_min : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-M ^ 2 / 2)
  have hsqrt_pi : 0 < Real.sqrt (2 * Real.pi) := by
    have hpi : 0 < Real.pi := Real.pi_pos
    exact Real.sqrt_pos.mpr (by positivity)
  have hc_pos : 0 < c_min := by
    dsimp [c_min]
    positivity
  have hdens : ∀ x ∈ Set.Icc a b, c_min ≤ ProbabilityTheory.gaussianPDFReal 0 1 x := by
    intro x hx
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [NNReal.coe_one, sub_zero, mul_one]
    have hx_abs : |x| ≤ M := abs_le.mpr ⟨by linarith [hx.1, neg_abs_le a, le_max_left (|a|) (|b|)],
      by linarith [hx.2, le_abs_self b, le_max_right (|a|) (|b|)]⟩
    have hx_sq : x ^ 2 ≤ M ^ 2 := by
      nlinarith [abs_nonneg x, sq_abs x]
    have hexp_le : Real.exp (-M ^ 2 / 2) ≤ Real.exp (-x ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  have hvol_le : ∫ x in Set.Icc a b, c_min ≤
      ∫ x in Set.Icc a b, ProbabilityTheory.gaussianPDFReal 0 1 x :=
    setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc hdens
  rw [setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul] at hvol_le
  have hlen_pos : 0 < b - a := sub_pos.mpr hab
  nlinarith

private lemma measurable_tsum_affine_sq_of {Ω : Type*} (m' : MeasurableSpace Ω)
    (a b : ℕ → ℝ) (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable[m'] (f k))
    (hsumm : ∀ ω, Summable fun k : ℕ ↦ (a k + b k * f k ω) ^ 2) :
    Measurable[m'] (fun ω ↦ ∑' k : ℕ, (a k + b k * f k ω) ^ 2) := by
  let _ : MeasurableSpace Ω := m'
  refine measurable_of_tendsto_metrizable
    (f := fun N : ℕ ↦ fun ω : Ω ↦ ∑ k ∈ Finset.range N, (a k + b k * f k ω) ^ 2)
    (fun N ↦ Finset.measurable_sum _ fun k _ ↦
      ((measurable_const.add (measurable_const.mul (hf k))).pow_const 2))
    ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact (hsumm ω).hasSum.tendsto_sum_nat

/-- Positive definiteness of the population design Gram matrix
`popDesignMatrix witnessMeasure 0 l2UnitIntervalBasis J K (1 / 2) witnessCovariate.X₁` for all
$J \ge 1$ and $K \in \mathbb{N}$. -/
theorem witness_popDesignMatrix_posDef {J : ℕ} (K : ℕ) (hJ : 1 ≤ J) :
    (popDesignMatrix witnessMeasure 0 l2UnitIntervalBasis J K (1 / 2)
      witnessCovariate.X₁).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (popDesignMatrix_isSymm witnessMeasure 0 l2UnitIntervalBasis J K (1 / 2) witnessCovariate.X₁)
    fun c hc ↦ ?_
  simp only [star_trivial]
  rw [dotProduct_popDesignMatrix_mulVec witnessMeasure 0 l2UnitIntervalBasis J K (1 / 2)
    witnessCovariate.X₁ (fun k k' ↦ witness_integrable_gram J K (1 / 2) k k') c c]
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hc
  let Q : MvPolynomial (Fin J) ℝ := ∑ k : multiIndexSet J K,
    MvPolynomial.C (c k) * ∏ l : Fin J, (MvPolynomial.X l) ^ (k.1 l)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    let m₀ : Fin J →₀ ℕ := Finsupp.equivFunOnFinite.symm k₀.1
    have hcoeff : Q.coeff m₀ = c k₀ := by
      have hterm : ∀ k : multiIndexSet J K,
          (MvPolynomial.C (c k) * ∏ l : Fin J, (MvPolynomial.X l) ^ (k.1 l)).coeff m₀ =
            if k = k₀ then c k₀ else 0 := by
        intro k
        let mk : Fin J →₀ ℕ := Finsupp.equivFunOnFinite.symm k.1
        have hprod : (∏ l : Fin J, (MvPolynomial.X l : MvPolynomial (Fin J) ℝ) ^ (k.1 l)) =
            MvPolynomial.monomial mk (1 : ℝ) := by
          have hind_eq : (Finsupp.indicator Finset.univ fun l _ ↦ k.1 l) = mk := by
            ext l
            simp [mk]
          rw [MvPolynomial.prod_X_pow k.1 Finset.univ, hind_eq]
        rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        by_cases hkk₀ : k = k₀
        · subst hkk₀; simp [mk, m₀]
        · have hne_m : mk ≠ m₀ := fun heq ↦ hkk₀ (Subtype.ext (by
            simpa [mk, m₀] using congrArg Finsupp.equivFunOnFinite heq))
          simp [hkk₀, hne_m]
      have hsum : Q.coeff m₀ = ∑ k : multiIndexSet J K,
          (MvPolynomial.C (c k) * ∏ l : Fin J, (MvPolynomial.X l) ^ (k.1 l)).coeff m₀ := by
        dsimp [Q]
        exact map_sum (MvPolynomial.lcoeff ℝ m₀) _ _
      rw [hsum]
      simp_rw [hterm]
      simp
    have hc0 : c k₀ = 0 := by
      rw [← hcoeff, hQ0]
      simp
    exact hk₀ hc0
  set r : ℝ := 1 / (8 * (J : ℝ))
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    positivity
  obtain ⟨u, hu_box, hu_ne⟩ := exists_eval_ne_zero_in_box J Q hr_pos hQ_ne
  have hQ_cont : Continuous fun v : Fin J → ℝ ↦ MvPolynomial.eval v Q := by
    have hfun : (fun v : Fin J → ℝ ↦ MvPolynomial.eval v Q) = fun v ↦
        ∑ k : multiIndexSet J K, c k * ∏ l : Fin J, (v l) ^ (k.1 l) := by
      funext v
      dsimp [Q]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
    rw [hfun]
    fun_prop
  have heps_pos : 0 < |MvPolynomial.eval u Q| / 2 := by
    have : 0 < |MvPolynomial.eval u Q| := abs_pos.mpr hu_ne
    linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hQ_cont.continuousAt
    (|MvPolynomial.eval u Q| / 2) heps_pos
  set ρ : ℝ := min r (δ₀ / 2)
  have hρ_pos : 0 < ρ := lt_min hr_pos (by linarith)
  let Bcoords : Set WitnessSpace :=
    ⋂ l : Fin J, {ω : WitnessSpace | witnessCovariate.eta l.val ω ∈
      Set.Icc ((u l - ρ) / Real.sqrt (witnessLam l.val))
        ((u l + ρ) / Real.sqrt (witnessLam l.val))}
  let Btail : Set WitnessSpace := {ω : WitnessSpace | tailAfterJ witnessCovariate 0 J ω ≤ 3 / 16}
  have hBcoords_meas : MeasurableSet Bcoords := MeasurableSet.iInter fun l ↦
    (witnessCovariate.eta_measurable l.val) measurableSet_Icc
  have hBtail_meas : MeasurableSet Btail :=
    measurableSet_le (measurable_tailAfterJ witnessCovariate 0 J) measurable_const
  have hbox_sub : ∀ ω ∈ Bcoords ∩ Btail,
      witnessCovariate.X₁ ω ∈ localBall 0 (1 / 2) ∧
        (|MvPolynomial.eval u Q| / 2) ^ 2 ≤
          localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) ^ 2 := by
    intro ω ⟨hωc, hωt⟩
    simp only [Bcoords, mem_iInter, mem_ofPred_eq, Set.mem_Icc] at hωc
    simp only [Btail, mem_ofPred_eq] at hωt
    let v : Fin J → ℝ := fun l ↦ ⟪witnessCovariate.X₁ ω - 0, l2UnitIntervalBasis l.val⟫_ℝ
    have hv_close : ∀ l : Fin J, |v l - u l| ≤ ρ := fun l ↦ by
      have hcoord : v l = Real.sqrt (witnessLam l.val) * witnessCovariate.eta l.val ω := by
        simpa [v] using witnessCovariate.coord_sub_eq 0 ω l.val
      have hsqrt_pos : 0 < Real.sqrt (witnessLam l.val) := Real.sqrt_pos.mpr (witnessLam_pos l.val)
      have hbounds := hωc l
      rw [div_le_iff₀ hsqrt_pos] at hbounds
      have hbounds' : u l - ρ ≤ Real.sqrt (witnessLam l.val) * witnessCovariate.eta l.val ω ∧
          Real.sqrt (witnessLam l.val) * witnessCovariate.eta l.val ω ≤ u l + ρ := by
        refine ⟨?_, ?_⟩
        · have hcomm : Real.sqrt (witnessLam l.val) * witnessCovariate.eta l.val ω =
              witnessCovariate.eta l.val ω * Real.sqrt (witnessLam l.val) := mul_comm _ _
          linarith [hbounds.1, hcomm]
        · exact ((le_div_iff₀' hsqrt_pos).mp (hωc l).2)
      rw [hcoord]
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    have hv_norm_ball : ‖witnessCovariate.X₁ ω - 0‖ ≤ 1 / 2 := by
      have hv_bound : ∀ l : Fin J, |v l| ≤ 2 * r := fun l ↦ by
        have h1 : |v l| ≤ |u l| + |v l - u l| := by
          calc
            |v l| = |(v l - u l) + u l| := by congr 1; ring
            _ ≤ |v l - u l| + |u l| := abs_add_le _ _
            _ = |u l| + |v l - u l| := add_comm _ _
        have h2 : |u l| < r := hu_box l
        have h3 : |v l - u l| ≤ r := (hv_close l).trans (min_le_left _ _)
        linarith
      have hv_sq_sum : ∑ l : Fin J, v l ^ 2 ≤ 1 / 16 := by
        have hJ_pos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
        have hterm : ∀ l : Fin J, v l ^ 2 ≤ (2 * r) ^ 2 := fun l ↦ by
          nlinarith [abs_nonneg (v l), sq_abs (v l), hv_bound l]
        calc
          ∑ l : Fin J, v l ^ 2 ≤ ∑ _ : Fin J, (2 * r) ^ 2 := Finset.sum_le_sum fun l _ ↦ hterm l
          _ = (J : ℝ) * (2 * r) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = 1 / (16 * (J : ℝ)) := by dsimp [r]; field_simp [hJ_pos.ne']; ring
          _ ≤ 1 / 16 := by
              have hJ1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
              exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have hnorm_sq : ‖witnessCovariate.X₁ ω - 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        rw [witnessCovariate.norm_sq_sub_eq_tsum 0 ω,
          ← (witnessCovariate.summable_coord_sq 0 ω).sum_add_tsum_nat_add J,
          ← Fin.sum_univ_eq_sum_range]
        have hhead_eq : ∑ l : Fin J,
            (⟪witnessCovariate.y - 0, l2UnitIntervalBasis l.val⟫_ℝ +
              Real.sqrt (witnessCovariate.lam l.val) * witnessCovariate.eta l.val ω) ^ 2 =
            ∑ l : Fin J, v l ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← witnessCovariate.coord_sub_eq 0 ω l.val]
        have htail_eq :
            (∑' k : ℕ, (⟪witnessCovariate.y - 0, l2UnitIntervalBasis (k + J)⟫_ℝ +
              Real.sqrt (witnessCovariate.lam (k + J)) *
                witnessCovariate.eta (k + J) ω) ^ 2) =
              tailAfterJ witnessCovariate 0 J ω := by
          rw [tailAfterJ_def]
          refine tsum_congr fun k ↦ ?_
          simp only [add_comm k J]
        rw [hhead_eq, htail_eq]
        linarith
      exact (le_abs_self _).trans ((sq_le_sq.mp hnorm_sq).trans_eq (abs_of_nonneg (by norm_num)))
    have hpoly_eq : localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) =
        MvPolynomial.eval v Q := by
      rw [localPolyEval_def]
      dsimp [Q]
      simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [monomialVal_def]
    have hdist_vu : dist v u < δ₀ := by
      rw [dist_pi_lt_iff hδ₀_pos]
      intro l
      rw [Real.dist_eq]
      exact (hv_close l).trans_lt (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hdiff_lt :
        |MvPolynomial.eval v Q - MvPolynomial.eval u Q| < |MvPolynomial.eval u Q| / 2 := by
      simpa [Real.dist_eq] using hδ₀ hdist_vu
    have hval_ge : |MvPolynomial.eval u Q| / 2 ≤ |MvPolynomial.eval v Q| := by
      have htri : |MvPolynomial.eval u Q| ≤
          |MvPolynomial.eval v Q| + |MvPolynomial.eval v Q - MvPolynomial.eval u Q| := by
        calc
          |MvPolynomial.eval u Q| =
              |MvPolynomial.eval v Q - (MvPolynomial.eval v Q - MvPolynomial.eval u Q)| := by
              congr 1; ring
          _ ≤ |MvPolynomial.eval v Q| + |MvPolynomial.eval v Q - MvPolynomial.eval u Q| :=
              abs_sub _ _
      linarith
    have hsq_ge : (|MvPolynomial.eval u Q| / 2) ^ 2 ≤ (MvPolynomial.eval v Q) ^ 2 := by
      nlinarith [abs_nonneg (MvPolynomial.eval v Q), sq_abs (MvPolynomial.eval v Q), hval_ge]
    refine ⟨mem_localBall_iff.mpr hv_norm_ball, ?_⟩
    rw [hpoly_eq]
    exact hsq_ge
  have hBcoords_pos : 0 < witnessMeasure.real Bcoords := by
    have hm_set : ∀ l : Fin J,
        MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap
          (fun ω : WitnessSpace ↦ witnessCovariate.eta l.val ω)]
          {ω : WitnessSpace | witnessCovariate.eta l.val ω ∈
            Set.Icc ((u l - ρ) / Real.sqrt (witnessLam l.val))
              ((u l + ρ) / Real.sqrt (witnessLam l.val))} := by
      intro l
      exact ⟨Set.Icc ((u l - ρ) / Real.sqrt (witnessLam l.val))
        ((u l + ρ) / Real.sqrt (witnessLam l.val)), measurableSet_Icc, rfl⟩
    have hind_fin : iIndepFun (fun l : Fin J ↦ fun ω : WitnessSpace ↦ witnessCovariate.eta l.val ω)
        witnessMeasure := witnessCovariate.eta_indep.precomp Fin.val_injective
    have hinter := hind_fin.meas_iInter hm_set
    have hB_eq : witnessMeasure Bcoords =
        ∏ l : Fin J, witnessMeasure {ω : WitnessSpace | witnessCovariate.eta l.val ω ∈
          Set.Icc ((u l - ρ) / Real.sqrt (witnessLam l.val))
            ((u l + ρ) / Real.sqrt (witnessLam l.val))} := hinter
    have hreal_eq : witnessMeasure.real Bcoords =
        ∏ l : Fin J, (ProbabilityTheory.gaussianReal 0 1).real
          (Set.Icc ((u l - ρ) / Real.sqrt (witnessLam l.val))
            ((u l + ρ) / Real.sqrt (witnessLam l.val))) := by
      rw [Measure.real, hB_eq, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun l _ ↦ ?_
      rw [← (witnessCovariate.eta_law l.val).map_eq, Measure.real,
        Measure.map_apply (witnessCovariate.eta_measurable l.val) measurableSet_Icc]
      rfl
    rw [hreal_eq]
    refine Finset.prod_pos fun l _ ↦ gaussianReal_std_Icc_pos ?_
    have hsqrt_pos : 0 < Real.sqrt (witnessLam l.val) := Real.sqrt_pos.mpr (witnessLam_pos l.val)
    exact div_lt_div_of_pos_right (by linarith) hsqrt_pos
  have hBtail_pos : 11 / 12 ≤ witnessMeasure.real Btail := by
    have hlint_tail :
        (∫⁻ ω, ENNReal.ofReal (tailAfterJ witnessCovariate 0 J ω) ∂witnessMeasure) =
          ENNReal.ofReal (∑' m : ℕ, witnessLam (J + m)) := by
      have hfun : (fun ω ↦ ENNReal.ofReal (tailAfterJ witnessCovariate 0 J ω)) =
          fun ω ↦ ∑' m : ℕ, ENNReal.ofReal (coordSqTerm witnessCovariate 0 (J + m) ω) := by
        funext ω
        rw [tailAfterJ_def, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
          ((witnessCovariate.summable_coord_sq 0 ω).comp_injective (add_right_injective J))]
        exact tsum_congr fun m ↦ by simp [coordSqTerm_def]
      rw [hfun, lintegral_tsum fun m ↦
        (measurable_coordSqTerm witnessCovariate 0 (J + m)).ennreal_ofReal.aemeasurable]
      have hterm : ∀ m : ℕ,
          (∫⁻ ω, ENNReal.ofReal (coordSqTerm witnessCovariate 0 (J + m) ω) ∂witnessMeasure) =
            ENNReal.ofReal (witnessLam (J + m)) := by
        intro m
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrable_coordSqTerm witnessCovariate 0 (J + m))
          (Filter.Eventually.of_forall (coordSqTerm_nonneg witnessCovariate 0 (J + m))),
          integral_coordSqTerm, witnessCovariate_y, witnessCovariate_lam]
        simp
      have hsumm_tail : Summable fun m : ℕ ↦ witnessLam (J + m) :=
        witnessLam_summable.comp_injective (add_right_injective J)
      simp_rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (witnessLam_pos _).le) hsumm_tail]
    have htail_int : Integrable (tailAfterJ witnessCovariate 0 J) witnessMeasure :=
      ⟨(measurable_tailAfterJ witnessCovariate 0 J).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (Filter.Eventually.of_forall (tailAfterJ_nonneg witnessCovariate 0 J))).mpr
          (hlint_tail ▸ ENNReal.ofReal_lt_top)⟩
    have htail_exp_le : ∫ ω, tailAfterJ witnessCovariate 0 J ω ∂witnessMeasure ≤ 1 / 64 := by
      rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae
        (f := tailAfterJ witnessCovariate 0 J)
        (Filter.Eventually.of_forall (tailAfterJ_nonneg witnessCovariate 0 J))
        (measurable_tailAfterJ witnessCovariate 0 J).aestronglyMeasurable, hlint_tail,
        ENNReal.toReal_ofReal (tsum_nonneg fun m ↦ (witnessLam_pos _).le)]
      have hsplit := witnessLam_summable.sum_add_tsum_nat_add J
      have hcomm : (∑' m : ℕ, witnessLam (J + m)) = ∑' m : ℕ, witnessLam (m + J) :=
        tsum_congr fun m ↦ by rw [add_comm]
      have hpart : 0 ≤ ∑ j ∈ Finset.range J, witnessLam j :=
        Finset.sum_nonneg fun j _ ↦ (witnessLam_pos j).le
      linarith [tsum_witnessLam_le]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall (tailAfterJ_nonneg witnessCovariate 0 J)) htail_int (3 / 16 : ℝ)
    have hcompl_sub : Btailᶜ ⊆ {ω | (3 / 16 : ℝ) ≤ tailAfterJ witnessCovariate 0 J ω} := by
      intro ω hω
      simp only [Btail, mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
      exact hω.le
    have h1 : (3 / 16 : ℝ) *
        witnessMeasure.real {ω | (3 / 16 : ℝ) ≤ tailAfterJ witnessCovariate 0 J ω} ≤ 1 / 64 := by
      rw [Measure.real]
      exact hmarkov.trans htail_exp_le
    have h2 : (3 / 16 : ℝ) * witnessMeasure.real Btailᶜ ≤ 1 / 64 :=
      (mul_le_mul_of_nonneg_left (measureReal_mono hcompl_sub) (by norm_num)).trans h1
    have htot : witnessMeasure.real Btail + witnessMeasure.real Btailᶜ = 1 := by
      rw [measureReal_add_measureReal_compl hBtail_meas, probReal_univ]
    linarith
  have hB_inter_pos : 0 < witnessMeasure.real (Bcoords ∩ Btail) := by
    let m : ℕ → MeasurableSpace WitnessSpace := fun j ↦
      MeasurableSpace.comap (witnessCovariate.eta j) (inferInstance : MeasurableSpace ℝ)
    let S₁ : Set ℕ := range (Fin.val : Fin J → ℕ)
    let S₂ : Set ℕ := range (fun m : ℕ ↦ J + m)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Set.disjoint_left]
      rintro _ ⟨l, rfl⟩ ⟨k, hk⟩
      have hl : (l : ℕ) < J := l.isLt
      dsimp only at hk
      omega
    have hind_sub : Indep (⨆ j ∈ S₁, m j) (⨆ j ∈ S₂, m j) witnessMeasure :=
      ProbabilityTheory.indep_iSup_of_disjoint
        (fun j ↦ (witnessCovariate.eta_measurable j).comap_le)
        witnessCovariate.eta_indep hdisj
    have hm1 : MeasurableSet[⨆ j ∈ S₁, m j] Bcoords := by
      refine MeasurableSet.iInter fun l ↦ ?_
      have h1 : Measurable[⨆ j ∈ S₁, m j] (witnessCovariate.eta l.val) :=
        (comap_measurable (witnessCovariate.eta l.val)).mono
          (le_biSup m (⟨l, rfl⟩ : l.val ∈ S₁)) le_rfl
      exact h1 measurableSet_Icc
    have hm2 : MeasurableSet[⨆ j ∈ S₂, m j] Btail := by
      have htail_eq : tailAfterJ witnessCovariate 0 J = fun ω ↦
          ∑' k : ℕ, (⟪witnessCovariate.y - 0, l2UnitIntervalBasis (J + k)⟫_ℝ +
            Real.sqrt (witnessCovariate.lam (J + k)) * witnessCovariate.eta (J + k) ω) ^ 2 :=
        funext (tailAfterJ_def witnessCovariate 0 J)
      have htail_m : Measurable[⨆ j ∈ S₂, m j] (tailAfterJ witnessCovariate 0 J) := by
        rw [htail_eq]
        exact measurable_tsum_affine_sq_of (⨆ j ∈ S₂, m j)
          (fun k ↦ ⟪witnessCovariate.y - 0, l2UnitIntervalBasis (J + k)⟫_ℝ)
          (fun k ↦ Real.sqrt (witnessCovariate.lam (J + k)))
          (fun k ↦ witnessCovariate.eta (J + k))
          (fun k ↦ (comap_measurable (witnessCovariate.eta (J + k))).mono
            (le_biSup m (show J + k ∈ S₂ from ⟨k, rfl⟩)) le_rfl)
          (fun ω ↦ (witnessCovariate.summable_coord_sq 0 ω).comp_injective
            (add_right_injective J))
      exact htail_m measurableSet_Iic
    have hprod_meas := (ProbabilityTheory.Indep_iff _ _ witnessMeasure).mp hind_sub
      Bcoords Btail hm1 hm2
    have hreal_prod :
        witnessMeasure.real (Bcoords ∩ Btail) =
          witnessMeasure.real Bcoords * witnessMeasure.real Btail := by
      rw [Measure.real, hprod_meas, ENNReal.toReal_mul]
      rfl
    rw [hreal_prod]
    exact mul_pos hBcoords_pos (by linarith)
  have hint_sq : Integrable (fun ω ↦ (localBall (0 : L2UnitInterval) (1 / 2)).indicator
      (fun _ ↦ localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) *
        localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω))
      (witnessCovariate.X₁ ω)) witnessMeasure := by
    have hcongr : (fun ω ↦ (localBall (0 : L2UnitInterval) (1 / 2)).indicator
        (fun _ ↦ localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) *
          localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω))
        (witnessCovariate.X₁ ω)) =
        fun ω ↦ ∑ k : multiIndexSet J K, ∑ k' : multiIndexSet J K,
          c k * (c k' * (localBall (0 : L2UnitInterval) (1 / 2)).indicator
            (fun _ ↦ monomialVal 0 l2UnitIntervalBasis J (witnessCovariate.X₁ ω) k.1 *
              monomialVal 0 l2UnitIntervalBasis J (witnessCovariate.X₁ ω) k'.1)
            (witnessCovariate.X₁ ω)) := by
      ext ω
      by_cases hω : witnessCovariate.X₁ ω ∈ localBall (0 : L2UnitInterval) (1 / 2)
      · simp only [hω, indicator_of_mem, localPolyEval_def, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
      · simp only [hω, not_false_eq_true, indicator_of_notMem, mul_zero, Finset.sum_const_zero]
    rw [hcongr]
    exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
      MeasureTheory.integrable_finsetSum _ fun k' _ ↦
        ((witness_integrable_gram J K (1 / 2) k k').const_mul _).const_mul _
  have hnonneg : ∀ ω, 0 ≤ (localBall (0 : L2UnitInterval) (1 / 2)).indicator
      (fun _ ↦ localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) *
        localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω))
      (witnessCovariate.X₁ ω) := fun ω ↦ by
    by_cases hω : witnessCovariate.X₁ ω ∈ localBall (0 : L2UnitInterval) (1 / 2)
    · simp only [hω, indicator_of_mem]; exact mul_self_nonneg _
    · simp only [hω, not_false_eq_true, indicator_of_notMem, le_refl]
  have hlower :
      (|MvPolynomial.eval u Q| / 2) ^ 2 * witnessMeasure.real (Bcoords ∩ Btail) ≤
        ∫ ω, (localBall (0 : L2UnitInterval) (1 / 2)).indicator
          (fun _ ↦ localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) *
            localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω))
          (witnessCovariate.X₁ ω) ∂witnessMeasure := by
    have hset_le :
        (|MvPolynomial.eval u Q| / 2) ^ 2 * witnessMeasure.real (Bcoords ∩ Btail) ≤
          ∫ ω in Bcoords ∩ Btail, (localBall (0 : L2UnitInterval) (1 / 2)).indicator
            (fun _ ↦ localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω) *
              localPolyEval 0 l2UnitIntervalBasis J K c (witnessCovariate.X₁ ω))
            (witnessCovariate.X₁ ω) ∂witnessMeasure := by
      have hconst_le := setIntegral_mono_on
        (integrableOn_const (C := (|MvPolynomial.eval u Q| / 2) ^ 2)
          (hs := measure_ne_top witnessMeasure (Bcoords ∩ Btail)))
        hint_sq.integrableOn (hBcoords_meas.inter hBtail_meas) fun ω hω ↦ by
        obtain ⟨hball, hval⟩ := hbox_sub ω hω
        have hball' : witnessCovariate.X₁ ω ∈ localBall (0 : L2UnitInterval) (1 / 2) := hball
        rw [indicator_of_mem hball', ← sq]
        exact hval
      rw [setIntegral_const, smul_eq_mul, mul_comm] at hconst_le
      exact hconst_le
    exact hset_le.trans (setIntegral_le_integral hint_sq (Filter.Eventually.of_forall hnonneg))
  have hpos_prod : 0 < (|MvPolynomial.eval u Q| / 2) ^ 2 * witnessMeasure.real (Bcoords ∩ Btail) :=
    mul_pos (sq_pos_of_pos heps_pos) hB_inter_pos
  exact lt_of_lt_of_le hpos_prod hlower

end DesignMatrixPosDef

end Papers.arxiv_2504_05819
