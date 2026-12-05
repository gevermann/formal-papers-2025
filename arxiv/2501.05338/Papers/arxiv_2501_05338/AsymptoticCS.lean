module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Kaplan, Wei Zhao, "Comparing
   latent inequality with ordinal data", arXiv:2501.05338 (v1),
   https://arxiv.org/abs/2501.05338, DOI: https://doi.org/10.1093/ectj/utac030. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05338.ConfidenceSets

import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Asymptotic Coverage of Inner Confidence Sets (Theorems 3.1, 3.2, and 3.3)

This module formalizes Assumptions 3.1 (`\label{a:ind}`) and 3.2 (`\label{a:normality}`), the
studentized extreme $t$-statistics (`\label{eqn:def-hatTX}`, `\label{eqn:def-hatTY}`), their
continuous-mapping asymptotic limits (`\label{eqn:TXhat-TYhat-asy}`, `\label{eqn:Thatjk-asy}`,
`\label{eqn:That-abs-asy}`), and the asymptotic validity theorems for Methods 3.1, 3.2, and 3.3:

- **Theorem 3.1 (`\label{res:CS-between}`)**: $\liminf P(\hat{\mathcal{T}}_X \subseteq
  \mathcal{T}_X) \ge 1 - \alpha$ for between-group latent quantile comparisons.
- **Theorem 3.2 (`\label{res:CS-within-fixed}`)**: $\liminf P(\hat{\mathcal{T}}_{Xj} \times
  \hat{\mathcal{T}}_{Yk} \subseteq \mathcal{T}_{Xj} \times \mathcal{T}_{Yk}) \ge 1 - \alpha$ for
  within-group interquantile range comparisons at a fixed category pair $j < k$.
- **Theorem 3.3 (`\label{res:CS-within-all}`)**: $\liminf P(\hat{\mathcal{T}} \subseteq
  \mathcal{T}) \ge 1 - \alpha$ for uniform within-group interquantile range comparisons across
  all category pairs $j < k$.
-/

open MeasureTheory ProbabilityTheory Filter Topology WithLp

namespace Papers.arxiv_2501_05338

@[expose] public section

/-! ### Assumptions 3.1 and 3.2: Sample Independence and Asymptotic Normality -/

section Assumptions

/-- High-level sampling framework of **Assumption 3.1** (`\label{a:ind}`, independence of the
$X$ and $Y$ samples) and **Assumption 3.2** (`\label{a:normality}`, joint asymptotic normality of
$\sqrt{n_X}(\hat{F}_X - F_X)$ and $\sqrt{n_Y}(\hat{F}_Y - F_Y)$ with consistent covariance
estimators $\hat{\mathbf{\Sigma}}_X \xrightarrow{p} \mathbf{\Sigma}_X$ and
$\hat{\mathbf{\Sigma}}_Y \xrightarrow{p} \mathbf{\Sigma}_Y$). -/
structure OrdinalAsymptoticModel where
  /-- Number of ordinal categories $J \ge 2$. -/
  J : ℕ
  /-- Non-degeneracy condition $J \ge 2$. -/
  hJ : 2 ≤ J
  /-- Population ordinal CDF $F_X(j) = P\{X \le j\}$. -/
  FX : ℕ → ℝ
  /-- Population ordinal CDF $F_Y(j) = P\{Y \le j\}$. -/
  FY : ℕ → ℝ
  /-- Asymptotic covariance matrix $\mathbf{\Sigma}_X$ of $\sqrt{n_X}(\hat{F}_X - F_X)$. -/
  SigmaX : Matrix (Fin (J - 1)) (Fin (J - 1)) ℝ
  /-- Asymptotic covariance matrix $\mathbf{\Sigma}_Y$ of $\sqrt{n_Y}(\hat{F}_Y - F_Y)$. -/
  SigmaY : Matrix (Fin (J - 1)) (Fin (J - 1)) ℝ
  /-- Positive asymptotic variance $\Sigma_{X, jj} > 0$ for $j = 1, \dots, J - 1$. -/
  hSigmaX_pos : ∀ a : Fin (J - 1), 0 < SigmaX a a
  /-- Positive asymptotic variance $\Sigma_{Y, jj} > 0$ for $j = 1, \dots, J - 1$. -/
  hSigmaY_pos : ∀ a : Fin (J - 1), 0 < SigmaY a a
  /-- Underlying probability space. -/
  Ω : Type*
  /-- Measurable space structure on `Ω`. -/
  [mΩ : MeasurableSpace Ω]
  /-- Probability measure on `Ω`. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  [hP : IsProbabilityMeasure P]
  /-- Sample sizes $n_X(k)$ along the asymptotic sequence. -/
  nX : ℕ → ℕ
  /-- Sample sizes $n_Y(k)$ along the asymptotic sequence. -/
  nY : ℕ → ℕ
  /-- Sample sizes $n_X(k)$ are positive. -/
  hnX_pos : ∀ k, 0 < nX k
  /-- Sample sizes $n_Y(k)$ are positive. -/
  hnY_pos : ∀ k, 0 < nY k
  /-- Estimated ordinal CDFs $\hat{F}_X(j)$. -/
  FhatX : ℕ → ℕ → Ω → ℝ
  /-- Estimated ordinal CDFs $\hat{F}_Y(j)$. -/
  FhatY : ℕ → ℕ → Ω → ℝ
  /-- Consistent covariance matrix estimators $\hat{\mathbf{\Sigma}}_X$. -/
  SigmahatX : ℕ → Ω → Matrix (Fin (J - 1)) (Fin (J - 1)) ℝ
  /-- Consistent covariance matrix estimators $\hat{\mathbf{\Sigma}}_Y$. -/
  SigmahatY : ℕ → Ω → Matrix (Fin (J - 1)) (Fin (J - 1)) ℝ
  /-- Measurability of $\hat{F}_X(j)$. -/
  hFhatX_meas : ∀ k j, Measurable (FhatX k j)
  /-- Measurability of $\hat{F}_Y(j)$. -/
  hFhatY_meas : ∀ k j, Measurable (FhatY k j)
  /-- Measurability of $\hat{\mathbf{\Sigma}}_X$. -/
  hSigmahatX_meas : ∀ k a b, Measurable (fun ω ↦ SigmahatX k ω a b)
  /-- Measurability of $\hat{\mathbf{\Sigma}}_Y$. -/
  hSigmahatY_meas : ∀ k a b, Measurable (fun ω ↦ SigmahatY k ω a b)
  /-- Assumption 3.1 (`\label{a:ind}`): independence of the $X$ and $Y$ sample statistics. -/
  hindep_XY : ∀ k, IndepFun
    (fun ω ↦ (fun a : Fin (J - 1) ↦ FhatX k (a.1 + 1) ω,
      fun a : Fin (J - 1) ↦ SigmahatX k ω a a))
    (fun ω ↦ (fun a : Fin (J - 1) ↦ FhatY k (a.1 + 1) ω,
      fun a : Fin (J - 1) ↦ SigmahatY k ω a a)) P
  /-- Assumption 3.2 (`\label{a:normality}`): $\sqrt{n_X}(\hat{F}_X - F_X) \xrightarrow{d}
  \mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_X)$. -/
  hnormX : TendstoInDistribution
    (fun k ω ↦ toLp 2 fun a : Fin (J - 1) ↦
      Real.sqrt (nX k) * (FhatX k (a.1 + 1) ω - FX (a.1 + 1)))
    atTop (id : EuclideanSpace ℝ (Fin (J - 1)) → EuclideanSpace ℝ (Fin (J - 1))) (fun _ ↦ P)
    (multivariateGaussian 0 SigmaX)
  /-- Assumption 3.2 (`\label{a:normality}`): $\sqrt{n_Y}(\hat{F}_Y - F_Y) \xrightarrow{d}
  \mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_Y)$. -/
  hnormY : TendstoInDistribution
    (fun k ω ↦ toLp 2 fun a : Fin (J - 1) ↦
      Real.sqrt (nY k) * (FhatY k (a.1 + 1) ω - FY (a.1 + 1)))
    atTop (id : EuclideanSpace ℝ (Fin (J - 1)) → EuclideanSpace ℝ (Fin (J - 1))) (fun _ ↦ P)
    (multivariateGaussian 0 SigmaY)
  /-- Assumption 3.2 (`\label{a:normality}`): $\hat{\mathbf{\Sigma}}_X \xrightarrow{p}
  \mathbf{\Sigma}_X$. -/
  hcovX : ∀ a b : Fin (J - 1),
    TendstoInMeasure P (fun k ω ↦ SigmahatX k ω a b) atTop (fun _ ↦ SigmaX a b)
  /-- Assumption 3.2 (`\label{a:normality}`): $\hat{\mathbf{\Sigma}}_Y \xrightarrow{p}
  \mathbf{\Sigma}_Y$. -/
  hcovY : ∀ a b : Fin (J - 1),
    TendstoInMeasure P (fun k ω ↦ SigmahatY k ω a b) atTop (fun _ ↦ SigmaY a b)

scoped instance instMeasurableSpaceOrdinalAsymptoticModel (M : OrdinalAsymptoticModel) :
    MeasurableSpace M.Ω := M.mΩ

scoped instance instIsProbabilityMeasureOrdinalAsymptoticModel (M : OrdinalAsymptoticModel) :
    IsProbabilityMeasure M.P := M.hP

/-- Instantiation of `OrdinalAsymptoticModel` (Assumptions 3.1 and 3.2) from independent i.i.d.
ordinal samples $(X_i)_{i \ge 0} \independent (Y_i)_{i \ge 0}$ via Proposition 3.1. -/
noncomputable def iidOrdinalAsymptoticModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (J : ℕ) (hJ : 2 ≤ J)
    (X Y : ℕ → Ω → ℕ) (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hindepX : iIndepFun X P) (hindepY : iIndepFun Y P)
    (hidentX : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hidentY : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (hindep_XY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hSigmaX_pos : ∀ a : Fin (J - 1),
      0 < ordinalCovMatrix (J - 1) (fun j ↦ P.real {ω | X 0 ω ≤ j}) a a)
    (hSigmaY_pos : ∀ a : Fin (J - 1),
      0 < ordinalCovMatrix (J - 1) (fun j ↦ P.real {ω | Y 0 ω ≤ j}) a a) :
    OrdinalAsymptoticModel where
  J := J
  hJ := hJ
  FX := fun j ↦ P.real {ω | X 0 ω ≤ j}
  FY := fun j ↦ P.real {ω | Y 0 ω ≤ j}
  SigmaX := ordinalCovMatrix (J - 1) (fun j ↦ P.real {ω | X 0 ω ≤ j})
  SigmaY := ordinalCovMatrix (J - 1) (fun j ↦ P.real {ω | Y 0 ω ≤ j})
  hSigmaX_pos := hSigmaX_pos
  hSigmaY_pos := hSigmaY_pos
  Ω := Ω
  P := P
  nX := fun k ↦ k + 1
  nY := fun k ↦ k + 1
  hnX_pos := fun k ↦ Nat.succ_pos k
  hnY_pos := fun k ↦ Nat.succ_pos k
  FhatX := fun k j ω ↦ empiricalOrdinalCdf X (k + 1) j ω
  FhatY := fun k j ω ↦ empiricalOrdinalCdf Y (k + 1) j ω
  SigmahatX := fun k ω ↦ empiricalOrdinalCov X (J - 1) (k + 1) ω
  SigmahatY := fun k ω ↦ empiricalOrdinalCov Y (J - 1) (k + 1) ω
  hFhatX_meas := fun k j ↦ measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (measurable_ordinalInd j).comp (hX i))
  hFhatY_meas := fun k j ↦ measurable_const.mul
    (Finset.measurable_sum _ fun i _ ↦ (measurable_ordinalInd j).comp (hY i))
  hSigmahatX_meas := fun k a b ↦ by
    simp only [empiricalOrdinalCov_def, ordinalCovMatrix_apply, empiricalOrdinalCdf_def]
    refine Measurable.mul ?_ ?_
    · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hX i))
    · exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hX i)))
  hSigmahatY_meas := fun k a b ↦ by
    simp only [empiricalOrdinalCov_def, ordinalCovMatrix_apply, empiricalOrdinalCdf_def]
    refine Measurable.mul ?_ ?_
    · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hY i))
    · exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_ordinalInd _).comp (hY i)))
  hindep_XY := fun k ↦ by
    let φX : (ℕ → ℕ) → (Fin (J - 1) → ℝ) × (Fin (J - 1) → ℝ) := fun x ↦
      (fun a ↦ ((k + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), ordinalInd (a.1 + 1) (x i)),
       fun a ↦ ordinalCovMatrix (J - 1)
         (fun j ↦ (k + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), ordinalInd j (x i)) a a)
    let φY : (ℕ → ℕ) → (Fin (J - 1) → ℝ) × (Fin (J - 1) → ℝ) := fun y ↦
      (fun a ↦ ((k + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), ordinalInd (a.1 + 1) (y i)),
       fun a ↦ ordinalCovMatrix (J - 1)
         (fun j ↦ (k + 1 : ℝ)⁻¹ * ∑ i ∈ Finset.range (k + 1), ordinalInd j (y i)) a a)
    have hφX : Measurable φX := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun a ↦ ?_) (measurable_pi_iff.mpr fun a ↦ ?_)
      · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_ordinalInd _).comp (measurable_pi_apply i))
      · simp only [ordinalCovMatrix_apply]
        refine Measurable.mul ?_ (measurable_const.sub ?_)
        · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (measurable_ordinalInd _).comp (measurable_pi_apply i))
        · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (measurable_ordinalInd _).comp (measurable_pi_apply i))
    have hφY : Measurable φY := by
      refine Measurable.prodMk (measurable_pi_iff.mpr fun a ↦ ?_) (measurable_pi_iff.mpr fun a ↦ ?_)
      · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_ordinalInd _).comp (measurable_pi_apply i))
      · simp only [ordinalCovMatrix_apply]
        refine Measurable.mul ?_ (measurable_const.sub ?_)
        · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (measurable_ordinalInd _).comp (measurable_pi_apply i))
        · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
            (measurable_ordinalInd _).comp (measurable_pi_apply i))
    convert hindep_XY.comp hφX hφY using 1
    · ext ω : 1
      refine Prod.ext (funext fun a ↦ by simp [φX, empiricalOrdinalCdf_def]) (funext fun a ↦ ?_)
      have hF : (fun j ↦ empiricalOrdinalCdf X (k + 1) j ω) =
          fun j ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (k + 1), ordinalInd j (X x ω) :=
        funext fun j ↦ by simp [empiricalOrdinalCdf_def]
      dsimp only [φX, Function.comp_apply]
      rw [empiricalOrdinalCov_def, hF]
      simp [Nat.cast_add, Nat.cast_one]
    · ext ω : 1
      refine Prod.ext (funext fun a ↦ by simp [φY, empiricalOrdinalCdf_def]) (funext fun a ↦ ?_)
      have hF : (fun j ↦ empiricalOrdinalCdf Y (k + 1) j ω) =
          fun j ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * ∑ x ∈ Finset.range (k + 1), ordinalInd j (Y x ω) :=
        funext fun j ↦ by simp [empiricalOrdinalCdf_def]
      dsimp only [φY, Function.comp_apply]
      rw [empiricalOrdinalCov_def, hF]
      simp [Nat.cast_add, Nat.cast_one]
  hnormX := by
    have h := empiricalOrdinalCdf_tendstoInDistribution (J - 1) hX hindepX hidentX
    have hshift : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := tendsto_add_atTop_nat 1
    exact ⟨fun k ↦ h.forall_aemeasurable (k + 1), h.aemeasurable_limit, h.tendsto.comp hshift⟩
  hnormY := by
    have h := empiricalOrdinalCdf_tendstoInDistribution (J - 1) hY hindepY hidentY
    have hshift : Tendsto (fun k : ℕ ↦ k + 1) atTop atTop := tendsto_add_atTop_nat 1
    exact ⟨fun k ↦ h.forall_aemeasurable (k + 1), h.aemeasurable_limit, h.tendsto.comp hshift⟩
  hcovX := fun a b ↦
    (empiricalOrdinalCov_tendstoInMeasure (J - 1) hX hindepX hidentX a b).comp
      (tendsto_add_atTop_nat 1)
  hcovY := fun a b ↦
    (empiricalOrdinalCov_tendstoInMeasure (J - 1) hY hindepY hidentY a b).comp
      (tendsto_add_atTop_nat 1)

end Assumptions

/-! ### Studentized $t$-Statistics and Asymptotic Distributions -/

section TStatistics

variable (M : OrdinalAsymptoticModel)

/-- Studentized $t$-statistic $\hat{t}_X(j) = \frac{\sqrt{n_X}[\hat{F}_X(j) - F_X(j)]}
{\sqrt{\hat{\Sigma}_{X, jj}}}$ of `\label{eqn:def-hatTX}` for $j = a + 1$. -/
noncomputable def tStatX (k : ℕ) (a : Fin (M.J - 1)) (ω : M.Ω) : ℝ :=
  Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) /
    Real.sqrt (M.SigmahatX k ω a a)

/-- Unfolding identity for `tStatX`. -/
@[simp, grind =]
lemma tStatX_def (k : ℕ) (a : Fin (M.J - 1)) (ω : M.Ω) :
    tStatX M k a ω =
      Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) /
        Real.sqrt (M.SigmahatX k ω a a) :=
  rfl

/-- Studentized $t$-statistic $\hat{t}_Y(j) = \frac{\sqrt{n_Y}[\hat{F}_Y(j) - F_Y(j)]}
{\sqrt{\hat{\Sigma}_{Y, jj}}}$ of `\label{eqn:def-hatTY}` for $j = a + 1$. -/
noncomputable def tStatY (k : ℕ) (a : Fin (M.J - 1)) (ω : M.Ω) : ℝ :=
  Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) /
    Real.sqrt (M.SigmahatY k ω a a)

/-- Unfolding identity for `tStatY`. -/
@[simp, grind =]
lemma tStatY_def (k : ℕ) (a : Fin (M.J - 1)) (ω : M.Ω) :
    tStatY M k a ω =
      Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) /
        Real.sqrt (M.SigmahatY k ω a a) :=
  rfl

/-- Minimum $t$-statistic $\hat{T}_X = \min_{j \in \{1, \dots, J - 1\}} \hat{t}_X(j)$ of
`\label{eqn:def-hatTX}`. -/
noncomputable def minTStatX (k : ℕ) (ω : M.Ω) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩ (fun a ↦ tStatX M k a ω)

/-- Maximum $t$-statistic $\hat{T}_Y = \max_{j \in \{1, \dots, J - 1\}} \hat{t}_Y(j)$ of
`\label{eqn:def-hatTY}`. -/
noncomputable def maxTStatY (k : ℕ) (ω : M.Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩ (fun a ↦ tStatY M k a ω)

/-- Fixed-pair extreme $t$-statistic $\hat{T}_{X, j, k} = \max\{-\hat{t}_X(j), \hat{t}_X(k)\}$ of
Section 3.3 (`\label{eqn:Thatjk-asy}`). -/
noncomputable def pairMaxTStatX (a b : Fin (M.J - 1)) (k : ℕ) (ω : M.Ω) : ℝ :=
  max (-tStatX M k a ω) (tStatX M k b ω)

/-- Unfolding identity for `pairMaxTStatX`. -/
@[simp, grind =]
lemma pairMaxTStatX_def (a b : Fin (M.J - 1)) (k : ℕ) (ω : M.Ω) :
    pairMaxTStatX M a b k ω = max (-tStatX M k a ω) (tStatX M k b ω) :=
  rfl

/-- Fixed-pair extreme $t$-statistic $\hat{T}_{Y, j, k} = \max\{\hat{t}_Y(j), -\hat{t}_Y(k)\}$ of
Section 3.3 (`\label{eqn:Thatjk-asy}`). -/
noncomputable def pairMaxTStatY (a b : Fin (M.J - 1)) (k : ℕ) (ω : M.Ω) : ℝ :=
  max (tStatY M k a ω) (-tStatY M k b ω)

/-- Unfolding identity for `pairMaxTStatY`. -/
@[simp, grind =]
lemma pairMaxTStatY_def (a b : Fin (M.J - 1)) (k : ℕ) (ω : M.Ω) :
    pairMaxTStatY M a b k ω = max (tStatY M k a ω) (-tStatY M k b ω) :=
  rfl

/-- Uniform maximum absolute $t$-statistic $\hat{T}_{|X|} = \max_{j \in \{1, \dots, J - 1\}}
|\hat{t}_X(j)|$ of Section 3.4 (`\label{eqn:That-abs-asy}`). -/
noncomputable def absMaxTStatX (k : ℕ) (ω : M.Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩ (fun a ↦ |tStatX M k a ω|)

/-- Unfolding identity for `absMaxTStatX`. -/
@[simp, grind =]
lemma absMaxTStatX_def (k : ℕ) (ω : M.Ω) :
    absMaxTStatX M k ω =
      Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        (fun a ↦ |tStatX M k a ω|) :=
  rfl

/-- Uniform maximum absolute $t$-statistic $\hat{T}_{|Y|} = \max_{j \in \{1, \dots, J - 1\}}
|\hat{t}_Y(j)|$ of Section 3.4 (`\label{eqn:That-abs-asy}`). -/
noncomputable def absMaxTStatY (k : ℕ) (ω : M.Ω) : ℝ :=
  Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩ (fun a ↦ |tStatY M k a ω|)

/-- Unfolding identity for `absMaxTStatY`. -/
@[simp, grind =]
lemma absMaxTStatY_def (k : ℕ) (ω : M.Ω) :
    absMaxTStatY M k ω =
      Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        (fun a ↦ |tStatY M k a ω|) :=
  rfl

/-- Regularized Studentized coordinate map $g_X(w, s)_a = w_a / \sqrt{\max(s_a, \Sigma_{X, aa}/2)}$,
which is globally continuous and agrees with $(D_X w)_a = w_a / \sqrt{\Sigma_{X, aa}}$ at
$s_a = \Sigma_{X, aa}$ and with $\hat{t}_X(a + 1)$ whenever $\hat{\Sigma}_{X, aa} >
\Sigma_{X, aa}/2$. -/
noncomputable def regStudentX (w : EuclideanSpace ℝ (Fin (M.J - 1)))
    (s : EuclideanSpace ℝ (Fin (M.J - 1))) (a : Fin (M.J - 1)) : ℝ :=
  w a / Real.sqrt (max (s a) (M.SigmaX a a / 2))

/-- Unfolding identity for `regStudentX`. -/
@[simp, grind =]
lemma regStudentX_def (w : EuclideanSpace ℝ (Fin (M.J - 1)))
    (s : EuclideanSpace ℝ (Fin (M.J - 1))) (a : Fin (M.J - 1)) :
    regStudentX M w s a = w a / Real.sqrt (max (s a) (M.SigmaX a a / 2)) :=
  rfl

/-- Regularized Studentized coordinate map $g_Y(w, s)_a = w_a / \sqrt{\max(s_a, \Sigma_{Y, aa}/2)}$,
which is globally continuous and agrees with $(D_Y w)_a = w_a / \sqrt{\Sigma_{Y, aa}}$ at
$s_a = \Sigma_{Y, aa}$ and with $\hat{t}_Y(a + 1)$ whenever $\hat{\Sigma}_{Y, aa} >
\Sigma_{Y, aa}/2$. -/
noncomputable def regStudentY (w : EuclideanSpace ℝ (Fin (M.J - 1)))
    (s : EuclideanSpace ℝ (Fin (M.J - 1))) (a : Fin (M.J - 1)) : ℝ :=
  w a / Real.sqrt (max (s a) (M.SigmaY a a / 2))

/-- Unfolding identity for `regStudentY`. -/
@[simp, grind =]
lemma regStudentY_def (w : EuclideanSpace ℝ (Fin (M.J - 1)))
    (s : EuclideanSpace ℝ (Fin (M.J - 1))) (a : Fin (M.J - 1)) :
    regStudentY M w s a = w a / Real.sqrt (max (s a) (M.SigmaY a a / 2)) :=
  rfl

lemma continuous_regStudentX (a : Fin (M.J - 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (M.J - 1)) × EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      regStudentX M p.1 p.2 a) := by
  unfold regStudentX
  refine Continuous.div ?_ ?_ fun p ↦ ?_
  · exact (EuclideanSpace.proj a).continuous.comp continuous_fst
  · exact Real.continuous_sqrt.comp
      (((EuclideanSpace.proj a).continuous.comp continuous_snd).max continuous_const)
  · have hpos : 0 < M.SigmaX a a / 2 := half_pos (M.hSigmaX_pos a)
    exact (Real.sqrt_pos.mpr (lt_max_of_lt_right hpos)).ne'

lemma continuous_regStudentY (a : Fin (M.J - 1)) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (M.J - 1)) × EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      regStudentY M p.1 p.2 a) := by
  unfold regStudentY
  refine Continuous.div ?_ ?_ fun p ↦ ?_
  · exact (EuclideanSpace.proj a).continuous.comp continuous_fst
  · exact Real.continuous_sqrt.comp
      (((EuclideanSpace.proj a).continuous.comp continuous_snd).max continuous_const)
  · have hpos : 0 < M.SigmaY a a / 2 := half_pos (M.hSigmaY_pos a)
    exact (Real.sqrt_pos.mpr (lt_max_of_lt_right hpos)).ne'

/-- Limiting random variable $\Phi(\min(\mathbf{D}_X \mathbf{W}))$ of
`\label{eqn:TXhat-TYhat-asy}` evaluated at a draw $w \in \mathbb{R}^{J - 1}$ from
$\mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_X)$. -/
noncomputable def limitPhiMinX (w : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (Finset.univ.inf' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
    fun a ↦ w a / Real.sqrt (M.SigmaX a a))

/-- Limiting random variable $\Phi(\max(\mathbf{D}_Y \mathbf{M}))$ of
`\label{eqn:TXhat-TYhat-asy}` evaluated at a draw $m \in \mathbb{R}^{J - 1}$ from
$\mathrm{N}(\mathbf{0}, \mathbf{\Sigma}_Y)$. -/
noncomputable def limitPhiMaxY (m : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
    fun a ↦ m a / Real.sqrt (M.SigmaY a a))

/-- Limiting random variable
$\Phi(\max\{(-\mathbf{D}_X \mathbf{W})_j, (\mathbf{D}_X \mathbf{W})_k\})$
of `\label{eqn:Thatjk-asy}`. -/
noncomputable def limitPhiPairMaxX (a b : Fin (M.J - 1))
    (w : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (max (-(w a / Real.sqrt (M.SigmaX a a))) (w b / Real.sqrt (M.SigmaX b b)))

/-- Unfolding identity for `limitPhiPairMaxX`. -/
@[simp, grind =]
lemma limitPhiPairMaxX_def (a b : Fin (M.J - 1)) (w : EuclideanSpace ℝ (Fin (M.J - 1))) :
    limitPhiPairMaxX M a b w =
      stdNormalCdf (max (-(w a / Real.sqrt (M.SigmaX a a))) (w b / Real.sqrt (M.SigmaX b b))) :=
  rfl

/-- Limiting random variable
$\Phi(\max\{(\mathbf{D}_Y \mathbf{M})_j, (-\mathbf{D}_Y \mathbf{M})_k\})$
of `\label{eqn:Thatjk-asy}`. -/
noncomputable def limitPhiPairMaxY (a b : Fin (M.J - 1))
    (m : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (max (m a / Real.sqrt (M.SigmaY a a)) (-(m b / Real.sqrt (M.SigmaY b b))))

/-- Unfolding identity for `limitPhiPairMaxY`. -/
@[simp, grind =]
lemma limitPhiPairMaxY_def (a b : Fin (M.J - 1)) (m : EuclideanSpace ℝ (Fin (M.J - 1))) :
    limitPhiPairMaxY M a b m =
      stdNormalCdf (max (m a / Real.sqrt (M.SigmaY a a)) (-(m b / Real.sqrt (M.SigmaY b b)))) :=
  rfl

/-- Limiting random variable $\Phi(\max(|\mathbf{D}_X \mathbf{W}|))$ of
`\label{eqn:That-abs-asy}`. -/
noncomputable def limitPhiAbsMaxX (w : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
    fun a ↦ |w a / Real.sqrt (M.SigmaX a a)|)

/-- Unfolding identity for `limitPhiAbsMaxX`. -/
@[simp, grind =]
lemma limitPhiAbsMaxX_def (w : EuclideanSpace ℝ (Fin (M.J - 1))) :
    limitPhiAbsMaxX M w =
      stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ |w a / Real.sqrt (M.SigmaX a a)|) :=
  rfl

/-- Limiting random variable $\Phi(\max(|\mathbf{D}_Y \mathbf{M}|))$ of
`\label{eqn:That-abs-asy}`. -/
noncomputable def limitPhiAbsMaxY (m : EuclideanSpace ℝ (Fin (M.J - 1))) : ℝ :=
  stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
    fun a ↦ |m a / Real.sqrt (M.SigmaY a a)|)

/-- Unfolding identity for `limitPhiAbsMaxY`. -/
@[simp, grind =]
lemma limitPhiAbsMaxY_def (m : EuclideanSpace ℝ (Fin (M.J - 1))) :
    limitPhiAbsMaxY M m =
      stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ |m a / Real.sqrt (M.SigmaY a a)|) :=
  rfl

lemma tendsto_finset_sum_zero {ι α : Type*} (s : Finset ι)
    (f : ι → α → ℝ) {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      rw [Finset.sum_insert ha]
    rw [hsum, ← zero_add (0 : ℝ)]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma continuous_finset_inf' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.inf' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs' ih =>
    have heq : (fun x ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) fun i ↦ f i x) =
        fun x ↦ min (f a x) (s.inf' hs' fun i ↦ f i x) := by
      ext x
      rw [Finset.inf'_cons]
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α] {s : Finset ι}
    (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs fun i ↦ f i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | @cons a s ha hs' ih =>
    have heq : (fun x ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun i ↦ f i x) =
        fun x ↦ max (f a x) (s.sup' hs' fun i ↦ f i x) := by
      ext x
      rw [Finset.sup'_cons]
    rw [heq]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

lemma diagSigmahatX_tendstoInMeasure :
    TendstoInMeasure M.P
      (fun k ω (a : Fin (M.J - 1)) ↦ M.SigmahatX k ω a a)
      atTop
      (fun _ (a : Fin (M.J - 1)) ↦ M.SigmaX a a) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
      (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovX a a)) ε hε)
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  have hsub : {ω | ε ≤ ‖(fun a : Fin (M.J - 1) ↦ M.SigmahatX k ω a a) -
      (fun a : Fin (M.J - 1) ↦ M.SigmaX a a)‖} ⊆
      ⋃ a : Fin (M.J - 1), {ω | ε ≤ ‖M.SigmahatX k ω a a - M.SigmaX a a‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    have hlt : ‖(fun a : Fin (M.J - 1) ↦ M.SigmahatX k ω a a) -
        (fun a : Fin (M.J - 1) ↦ M.SigmaX a a)‖ < ε :=
      (pi_norm_lt_iff hε).mpr fun a ↦ lt_of_not_ge (hnot a)
    exact not_le_of_gt hlt hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

lemma diagSigmahatY_tendstoInMeasure :
    TendstoInMeasure M.P
      (fun k ω (a : Fin (M.J - 1)) ↦ M.SigmahatY k ω a a)
      atTop
      (fun _ (a : Fin (M.J - 1)) ↦ M.SigmaY a a) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
      (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovY a a)) ε hε)
    (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
  have hsub : {ω | ε ≤ ‖(fun a : Fin (M.J - 1) ↦ M.SigmahatY k ω a a) -
      (fun a : Fin (M.J - 1) ↦ M.SigmaY a a)‖} ⊆
      ⋃ a : Fin (M.J - 1), {ω | ε ≤ ‖M.SigmahatY k ω a a - M.SigmaY a a‖} := by
    intro ω hω
    rw [Set.mem_ofPred_eq] at hω
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    have hlt : ‖(fun a : Fin (M.J - 1) ↦ M.SigmahatY k ω a a) -
        (fun a : Fin (M.J - 1) ↦ M.SigmaY a a)‖ < ε :=
      (pi_norm_lt_iff hε).mpr fun a ↦ lt_of_not_ge (hnot a)
    exact not_le_of_gt hlt hω
  exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)

/-- Continuous-mapping + Slutsky limit (`\label{eqn:TXhat-TYhat-asy}`):
$\Phi(\min_a \mathrm{regStudentX}_a) \xrightarrow{d} \Phi(\min(\mathbf{D}_X \mathbf{W}))$. -/
theorem phiMinRegStudentX_tendstoInDistribution :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (Finset.univ.inf' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ regStudentX M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a))
      atTop (limitPhiMinX M) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaX) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (Finset.univ.inf' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
      fun a ↦ regStudentX M p.1 (toLp 2 p.2) a)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (continuous_finset_inf' _ _ fun a _ ↦
        (continuous_regStudentX M a).comp
          (continuous_fst.prodMk
            ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp
              continuous_snd)))
  have hlim_eq : g ∘ (fun w : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (w, fun a : Fin (M.J - 1) ↦ M.SigmaX a a)) = limitPhiMinX M := by
    ext w
    dsimp only [Function.comp_apply, g, limitPhiMinX, regStudentX]
    congr 2
    ext a
    have hle : M.SigmaX a a / 2 ≤ M.SigmaX a a := half_le_self (M.hSigmaX_pos a).le
    rw [max_eq_left hle]
  rw [← hlim_eq]
  refine M.hnormX.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatX_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun a ↦ M.hSigmahatX_meas k a a).aemeasurable

/-- Continuous-mapping + Slutsky limit (`\label{eqn:TXhat-TYhat-asy}`):
$\Phi(\max_a \mathrm{regStudentY}_a) \xrightarrow{d} \Phi(\max(\mathbf{D}_Y \mathbf{M}))$. -/
theorem phiMaxRegStudentY_tendstoInDistribution :
    TendstoInDistribution
      (fun k ω ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
        fun a ↦ regStudentY M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a))
      atTop (limitPhiMaxY M) (fun _ ↦ M.P) (multivariateGaussian 0 M.SigmaY) := by
  let g : EuclideanSpace ℝ (Fin (M.J - 1)) × (Fin (M.J - 1) → ℝ) → ℝ :=
    fun p ↦ stdNormalCdf (Finset.univ.sup' ⟨⟨0, by have := M.hJ; omega⟩, Finset.mem_univ _⟩
      fun a ↦ regStudentY M p.1 (toLp 2 p.2) a)
  have hg_cont : Continuous g :=
    stdNormalCdf_continuous.comp
      (continuous_finset_sup' _ _ fun a _ ↦
        (continuous_regStudentY M a).comp
          (continuous_fst.prodMk
            ((EuclideanSpace.equiv (Fin (M.J - 1)) ℝ).symm.continuous.comp
              continuous_snd)))
  have hlim_eq : g ∘ (fun m : EuclideanSpace ℝ (Fin (M.J - 1)) ↦
      (m, fun a : Fin (M.J - 1) ↦ M.SigmaY a a)) = limitPhiMaxY M := by
    ext m
    dsimp only [Function.comp_apply, g, limitPhiMaxY, regStudentY]
    congr 2
    ext a
    have hle : M.SigmaY a a / 2 ≤ M.SigmaY a a := half_le_self (M.hSigmaY_pos a).le
    rw [max_eq_left hle]
  rw [← hlim_eq]
  refine M.hnormY.continuous_comp_prodMk_of_tendstoInMeasure_const hg_cont
    (diagSigmahatY_tendstoInMeasure M) fun k ↦ ?_
  exact (measurable_pi_iff.mpr fun a ↦ M.hSigmahatY_meas k a a).aemeasurable

end TStatistics

/-! ### Asymptotic Coverage Theorems (Theorems 3.1, 3.2, and 3.3) -/

section CoverageTheorems

variable (M : OrdinalAsymptoticModel)

/-- Helper: if $X_k \xrightarrow{d} Z$ and $c$ is a continuity point of the law of $Z$, then
$P\{c \le X_k\} \to P'\{c \le Z\}$. -/
lemma tendsto_measureReal_Ici_of_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hconv : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    {c : ℝ} (hnoatom : (P'.map Z) {c} = 0) :
    Tendsto (fun k ↦ P.real {ω | c ≤ X k ω}) atTop (𝓝 (P'.real {ω' | c ≤ Z ω'})) := by
  have hfront : (P'.map Z) (frontier (Set.Ici c)) = 0 := by
    rw [frontier_Ici]
    exact hnoatom
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hconv.tendsto hfront
  have htoReal := (ENNReal.tendsto_toReal (measure_ne_top (P'.map Z) (Set.Ici c))).comp hport
  have hlim : ((P'.map Z) (Set.Ici c)).toReal = P'.real {ω' | c ≤ Z ω'} := by
    rw [← Measure.real, map_measureReal_apply_of_aemeasurable hconv.aemeasurable_limit
      measurableSet_Ici]
    rfl
  rw [hlim] at htoReal
  refine htoReal.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply, ProbabilityMeasure.coe_mk]
  rw [← Measure.real, map_measureReal_apply_of_aemeasurable (hconv.forall_aemeasurable k)
    measurableSet_Ici]
  rfl

/-- Helper: if $X_k \xrightarrow{d} Z$ and $c$ is a continuity point of the law of $Z$, then
$P\{X_k \le c\} \to P'\{Z \le c\}$. -/
lemma tendsto_measureReal_Iic_of_tendstoInDistribution {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ}
    (hconv : TendstoInDistribution X atTop Z (fun _ ↦ P) P')
    {c : ℝ} (hnoatom : (P'.map Z) {c} = 0) :
    Tendsto (fun k ↦ P.real {ω | X k ω ≤ c}) atTop (𝓝 (P'.real {ω' | Z ω' ≤ c})) := by
  have hfront : (P'.map Z) (frontier (Set.Iic c)) = 0 := by
    rw [frontier_Iic]
    exact hnoatom
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hconv.tendsto hfront
  have htoReal := (ENNReal.tendsto_toReal (measure_ne_top (P'.map Z) (Set.Iic c))).comp hport
  have hlim : ((P'.map Z) (Set.Iic c)).toReal = P'.real {ω' | Z ω' ≤ c} := by
    rw [← Measure.real, map_measureReal_apply_of_aemeasurable hconv.aemeasurable_limit
      measurableSet_Iic]
    rfl
  rw [hlim] at htoReal
  refine htoReal.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only [Function.comp_apply, ProbabilityMeasure.coe_mk]
  rw [← Measure.real, map_measureReal_apply_of_aemeasurable (hconv.forall_aemeasurable k)
    measurableSet_Iic]
  rfl

/-- **Theorem 3.1 (`\label{res:CS-between}`)**: under Assumptions 3.1 (`\label{a:ind}`) and
3.2 (`\label{a:normality}`), the inner confidence set $\hat{\mathcal{T}}_X$ of Method 3.1
(`\label{meth:CS-between}`) achieves asymptotic coverage
$$\liminf_{k \to \infty} P(\hat{\mathcal{T}}_X \subseteq \mathcal{T}_X) \ge 1 - \alpha$$
whenever $\tilde{\alpha}$ and $1 - \tilde{\beta}$ are the $1 - \sqrt{1 - \alpha}$ and
$\sqrt{1 - \alpha}$ continuity quantiles of $\Phi(\min(\mathbf{D}_X \mathbf{W}))$ and
$\Phi(\max(\mathbf{D}_Y \mathbf{M}))$. -/
theorem asymptotic_coverage_innerCSBetween {α tildeα tildeβ : ℝ}
    (htildeα0 : 0 < tildeα) (htildeα1 : tildeα < 1)
    (htildeβ0 : 0 < tildeβ) (htildeβ1 : tildeβ < 1)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | tildeα ≤ limitPhiMinX M w} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiMaxY M m ≤ 1 - tildeβ} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiMinX M)) {tildeα} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiMaxY M)) {1 - tildeβ} = 0) :
    Tendsto
      (fun k ↦ M.P.real {ω |
        (∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
          M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k)) ∧
        (∀ a : Fin (M.J - 1),
          M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1))})
      atTop (𝓝 (Real.sqrt (1 - α) * Real.sqrt (1 - α))) := by
  let idx0 : Fin (M.J - 1) := ⟨0, by have := M.hJ; omega⟩
  let SX_reg : ℕ → M.Ω → ℝ := fun k ω ↦
    stdNormalCdf (Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ fun a ↦
      regStudentX M
        (toLp 2 fun b : Fin (M.J - 1) ↦
          Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
        (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a)
  let SY_reg : ℕ → M.Ω → ℝ := fun k ω ↦
    stdNormalCdf (Finset.univ.sup' ⟨idx0, Finset.mem_univ _⟩ fun a ↦
      regStudentY M
        (toLp 2 fun b : Fin (M.J - 1) ↦
          Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
        (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a)
  have hSX_lim : Tendsto (fun k ↦ M.P.real {ω | tildeα ≤ SX_reg k ω}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqX]
    exact tendsto_measureReal_Ici_of_tendstoInDistribution
      (phiMinRegStudentX_tendstoInDistribution M) hcontX
  have hSY_lim : Tendsto (fun k ↦ M.P.real {ω | SY_reg k ω ≤ 1 - tildeβ}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    rw [← hqY]
    exact tendsto_measureReal_Iic_of_tendstoInDistribution
      (phiMaxRegStudentY_tendstoInDistribution M) hcontY
  have hbadX : Tendsto (fun k ↦ M.P.real {ω | ¬ ∀ a : Fin (M.J - 1),
      M.SigmaX a a / 2 < M.SigmahatX k ω a a}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
        (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovX a a)) (M.SigmaX a a / 2)
          (half_pos (M.hSigmaX_pos a)))
      (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    have hsub : {ω | ¬ ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a} ⊆
        ⋃ a : Fin (M.J - 1), {ω | M.SigmaX a a / 2 ≤ ‖M.SigmahatX k ω a a - M.SigmaX a a‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨a, ha⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith [not_lt.mp ha])
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hbadY : Tendsto (fun k ↦ M.P.real {ω | ¬ ∀ a : Fin (M.J - 1),
      M.SigmaY a a / 2 < M.SigmahatY k ω a a}) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_finset_sum_zero Finset.univ _ fun a _ ↦
        (tendstoInMeasure_iff_measureReal_norm.mp (M.hcovY a a)) (M.SigmaY a a / 2)
          (half_pos (M.hSigmaY_pos a)))
      (fun _ ↦ measureReal_nonneg) (fun k ↦ ?_)
    have hsub : {ω | ¬ ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a} ⊆
        ⋃ a : Fin (M.J - 1), {ω | M.SigmaY a a / 2 ≤ ‖M.SigmahatY k ω a a - M.SigmaY a a‖} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, not_forall] at hω
      rcases hω with ⟨a, ha⟩
      refine Set.mem_iUnion.mpr ⟨a, ?_⟩
      rw [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_sub_comm]
      exact (le_abs_self _).trans' (by linarith [not_lt.mp ha])
    exact (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
  have hevX : ∀ k, {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a} ∩
      {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)} =
      {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a} ∩
      {ω | tildeα ≤ SX_reg k ω} := by
    intro k
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hgood
    have hn_pos : (0 : ℝ) < M.nX k := Nat.cast_pos.mpr (M.hnX_pos k)
    have hreg_eq : ∀ a : Fin (M.J - 1),
        regStudentX M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nX k) * (M.FhatX k (b.1 + 1) ω - M.FX (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatX k ω b b) a =
        tStatX M k a ω := by
      intro a
      dsimp only [regStudentX, tStatX]
      rw [max_eq_left (hgood a).le]
    have hSX_eq : SX_reg k ω =
        stdNormalCdf (Finset.univ.inf' ⟨idx0, Finset.mem_univ _⟩ fun a ↦ tStatX M k a ω) := by
      dsimp only [SX_reg]
      congr 1
      exact Finset.inf'_congr (s := Finset.univ) (t := Finset.univ) _ rfl fun a _ ↦ hreg_eq a
    rw [hSX_eq, le_stdNormalCdf_iff htildeα0 htildeα1,
      Finset.le_inf'_iff ⟨idx0, Finset.mem_univ _⟩,
      stdNormalQuantile_one_sub htildeα0 htildeα1]
    simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun a ↦ ?_
    have hs_pos : 0 < Real.sqrt (M.SigmahatX k ω a a) :=
      Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a))
    dsimp only [tStatX]
    rw [le_div_iff₀ hs_pos, Real.sqrt_div (lt_trans (half_pos (M.hSigmaX_pos a)) (hgood a)).le]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (M.nX k))
      have hcancel : Real.sqrt (M.nX k) *
          (M.FhatX k (a.1 + 1) ω +
            (-stdNormalQuantile tildeα) *
              (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k))) =
          Real.sqrt (M.nX k) * (M.FhatX k (a.1 + 1) ω - M.FX (a.1 + 1)) +
            Real.sqrt (M.nX k) * M.FX (a.1 + 1) -
            stdNormalQuantile tildeα * Real.sqrt (M.SigmahatX k ω a a) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        ring
      linarith
    · intro h
      have hdiv := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (M.nX k))
      rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
      have hring : stdNormalQuantile tildeα * Real.sqrt (M.SigmahatX k ω a a) /
          Real.sqrt (M.nX k) =
          stdNormalQuantile tildeα *
            (Real.sqrt (M.SigmahatX k ω a a) / Real.sqrt (M.nX k)) := by ring
      linarith
  have hevY : ∀ k, {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a} ∩
      {ω | ∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)} =
      {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a} ∩
      {ω | SY_reg k ω ≤ 1 - tildeβ} := by
    intro k
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
    intro hgood
    have hn_pos : (0 : ℝ) < M.nY k := Nat.cast_pos.mpr (M.hnY_pos k)
    have hreg_eq : ∀ a : Fin (M.J - 1),
        regStudentY M
          (toLp 2 fun b : Fin (M.J - 1) ↦
            Real.sqrt (M.nY k) * (M.FhatY k (b.1 + 1) ω - M.FY (b.1 + 1)))
          (toLp 2 fun b : Fin (M.J - 1) ↦ M.SigmahatY k ω b b) a =
        tStatY M k a ω := by
      intro a
      dsimp only [regStudentY, tStatY]
      rw [max_eq_left (hgood a).le]
    have hSY_eq : SY_reg k ω =
        stdNormalCdf (Finset.univ.sup' ⟨idx0, Finset.mem_univ _⟩ fun a ↦ tStatY M k a ω) := by
      dsimp only [SY_reg]
      congr 1
      exact Finset.sup'_congr (s := Finset.univ) (t := Finset.univ) _ rfl fun a _ ↦ hreg_eq a
    rw [hSY_eq, stdNormalCdf_le_iff (sub_pos.mpr htildeβ1) (sub_lt_self 1 htildeβ0),
      Finset.sup'_le_iff ⟨idx0, Finset.mem_univ _⟩]
    simp only [Finset.mem_univ, forall_true_left]
    refine forall_congr' fun a ↦ ?_
    have hs_pos : 0 < Real.sqrt (M.SigmahatY k ω a a) :=
      Real.sqrt_pos.mpr (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a))
    dsimp only [tStatY]
    rw [div_le_iff₀ hs_pos, Real.sqrt_div (lt_trans (half_pos (M.hSigmaY_pos a)) (hgood a)).le]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (M.nY k))
      have hcancel : Real.sqrt (M.nY k) *
          (M.FhatY k (a.1 + 1) ω -
            stdNormalQuantile (1 - tildeβ) *
              (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k))) =
          Real.sqrt (M.nY k) * (M.FhatY k (a.1 + 1) ω - M.FY (a.1 + 1)) +
            Real.sqrt (M.nY k) * M.FY (a.1 + 1) -
            stdNormalQuantile (1 - tildeβ) * Real.sqrt (M.SigmahatY k ω a a) := by
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
        ring
      linarith
    · intro h
      have hdiv := div_le_div_of_nonneg_right h (Real.sqrt_nonneg (M.nY k))
      rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hn_pos).ne'] at hdiv
      have hring : stdNormalQuantile (1 - tildeβ) * Real.sqrt (M.SigmahatY k ω a a) /
          Real.sqrt (M.nY k) =
          stdNormalQuantile (1 - tildeβ) *
            (Real.sqrt (M.SigmahatY k ω a a) / Real.sqrt (M.nY k)) := by ring
      linarith
  have hPX_lim : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
      M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
        Real.sqrt (M.SigmahatX k ω a a / M.nX k)}) atTop (𝓝 (Real.sqrt (1 - α))) := by
    have hdiff : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)} -
        M.P.real {ω | tildeα ≤ SX_reg k ω}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hbadX.neg) hbadX (fun k ↦ ?_) (fun k ↦ ?_)
      · let G : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a}
        let A : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
          M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k)}
        let B : Set M.Ω := {ω | tildeα ≤ SX_reg k ω}
        have hGm : MeasurableSet G := by
          have heqG : G = ⋂ a : Fin (M.J - 1), {ω | M.SigmaX a a / 2 < M.SigmahatX k ω a a} := by
            ext ω
            simp [G]
          rw [heqG]
          exact MeasurableSet.iInter fun a ↦
            measurableSet_lt measurable_const (M.hSigmahatX_meas k a a)
        have hAsplit : M.P.real A = M.P.real (A ∩ G) + M.P.real (A \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hBsplit : M.P.real B = M.P.real (B ∩ G) + M.P.real (B \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hAG_eq : M.P.real (A ∩ G) = M.P.real (B ∩ G) := by
          congr 1
          simpa only [Set.inter_comm] using hevX k
        have hBGc : M.P.real (B \ G) ≤ M.P.real Gᶜ :=
          measureReal_mono (Set.sdiff_subset_compl B G)
        have h0A : 0 ≤ M.P.real (A \ G) := measureReal_nonneg
        have hGc_eq : Gᶜ = {ω | ∃ x, M.SigmahatX k ω x x ≤ M.SigmaX x x / 2} := by
          ext ω
          simp [G]
        rw [← hGc_eq]
        change -M.P.real Gᶜ ≤ M.P.real A - M.P.real B
        linarith
      · let G : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.SigmaX a a / 2 < M.SigmahatX k ω a a}
        let A : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
          M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω a a / M.nX k)}
        let B : Set M.Ω := {ω | tildeα ≤ SX_reg k ω}
        have hGm : MeasurableSet G := by
          have heqG : G = ⋂ a : Fin (M.J - 1), {ω | M.SigmaX a a / 2 < M.SigmahatX k ω a a} := by
            ext ω
            simp [G]
          rw [heqG]
          exact MeasurableSet.iInter fun a ↦
            measurableSet_lt measurable_const (M.hSigmahatX_meas k a a)
        have hAsplit : M.P.real A = M.P.real (A ∩ G) + M.P.real (A \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hBsplit : M.P.real B = M.P.real (B ∩ G) + M.P.real (B \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hAG_eq : M.P.real (A ∩ G) = M.P.real (B ∩ G) := by
          congr 1
          simpa only [Set.inter_comm] using hevX k
        have hAGc : M.P.real (A \ G) ≤ M.P.real Gᶜ :=
          measureReal_mono (Set.sdiff_subset_compl A G)
        have h0B : 0 ≤ M.P.real (B \ G) := measureReal_nonneg
        change M.P.real A - M.P.real B ≤ M.P.real Gᶜ
        linarith
    simpa using hdiff.add hSX_lim
  have hPY_lim : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1),
      M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
        Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)}) atTop
      (𝓝 (Real.sqrt (1 - α))) := by
    have hdiff : Tendsto (fun k ↦ M.P.real {ω | ∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)} -
        M.P.real {ω | SY_reg k ω ≤ 1 - tildeβ}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hbadY.neg) hbadY (fun k ↦ ?_) (fun k ↦ ?_)
      · let G : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a}
        let A : Set M.Ω := {ω | ∀ a : Fin (M.J - 1),
          M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)}
        let B : Set M.Ω := {ω | SY_reg k ω ≤ 1 - tildeβ}
        have hGm : MeasurableSet G := by
          have heqG : G = ⋂ a : Fin (M.J - 1), {ω | M.SigmaY a a / 2 < M.SigmahatY k ω a a} := by
            ext ω
            simp [G]
          rw [heqG]
          exact MeasurableSet.iInter fun a ↦
            measurableSet_lt measurable_const (M.hSigmahatY_meas k a a)
        have hAsplit : M.P.real A = M.P.real (A ∩ G) + M.P.real (A \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hBsplit : M.P.real B = M.P.real (B ∩ G) + M.P.real (B \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hAG_eq : M.P.real (A ∩ G) = M.P.real (B ∩ G) := by
          congr 1
          simpa only [Set.inter_comm] using hevY k
        have hBGc : M.P.real (B \ G) ≤ M.P.real Gᶜ :=
          measureReal_mono (Set.sdiff_subset_compl B G)
        have h0A : 0 ≤ M.P.real (A \ G) := measureReal_nonneg
        have hGc_eq : Gᶜ = {ω | ∃ x, M.SigmahatY k ω x x ≤ M.SigmaY x x / 2} := by
          ext ω
          simp [G]
        rw [← hGc_eq]
        change -M.P.real Gᶜ ≤ M.P.real A - M.P.real B
        linarith
      · let G : Set M.Ω := {ω | ∀ a : Fin (M.J - 1), M.SigmaY a a / 2 < M.SigmahatY k ω a a}
        let A : Set M.Ω := {ω | ∀ a : Fin (M.J - 1),
          M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)}
        let B : Set M.Ω := {ω | SY_reg k ω ≤ 1 - tildeβ}
        have hGm : MeasurableSet G := by
          have heqG : G = ⋂ a : Fin (M.J - 1), {ω | M.SigmaY a a / 2 < M.SigmahatY k ω a a} := by
            ext ω
            simp [G]
          rw [heqG]
          exact MeasurableSet.iInter fun a ↦
            measurableSet_lt measurable_const (M.hSigmahatY_meas k a a)
        have hAsplit : M.P.real A = M.P.real (A ∩ G) + M.P.real (A \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hBsplit : M.P.real B = M.P.real (B ∩ G) + M.P.real (B \ G) :=
          (measureReal_inter_add_sdiff hGm).symm
        have hAG_eq : M.P.real (A ∩ G) = M.P.real (B ∩ G) := by
          congr 1
          simpa only [Set.inter_comm] using hevY k
        have hAGc : M.P.real (A \ G) ≤ M.P.real Gᶜ :=
          measureReal_mono (Set.sdiff_subset_compl A G)
        have h0B : 0 ≤ M.P.real (B \ G) := measureReal_nonneg
        change M.P.real A - M.P.real B ≤ M.P.real Gᶜ
        linarith
    simpa using hdiff.add hSY_lim
  have hprod : ∀ k, M.P.real {ω |
      (∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)) ∧
      (∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1))} =
      M.P.real {ω | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)} *
      M.P.real {ω | ∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1)} := by
    intro k
    let SX_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | ∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        p.1 a + stdNormalQuantile (1 - tildeα) * Real.sqrt (p.2 a / M.nX k)}
    let SY_set : Set ((Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ)) :=
      {p | ∀ a : Fin (M.J - 1),
        p.1 a - stdNormalQuantile (1 - tildeβ) * Real.sqrt (p.2 a / M.nY k) ≤ M.FY (a.1 + 1)}
    have hSX_m : MeasurableSet SX_set := by
      have heqS : SX_set = ⋂ a : Fin (M.J - 1), {p : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) |
          M.FX (a.1 + 1) ≤
            p.1 a + stdNormalQuantile (1 - tildeα) * Real.sqrt (p.2 a / M.nX k)} := by
        ext p
        simp [SX_set]
      rw [heqS]
      exact MeasurableSet.iInter fun a ↦ measurableSet_le measurable_const
        (((measurable_pi_apply a).comp measurable_fst).add (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply a).comp measurable_snd).div_const _))))
    have hSY_m : MeasurableSet SY_set := by
      have heqS : SY_set = ⋂ a : Fin (M.J - 1), {p : (Fin (M.J - 1) → ℝ) × (Fin (M.J - 1) → ℝ) |
          p.1 a - stdNormalQuantile (1 - tildeβ) * Real.sqrt (p.2 a / M.nY k) ≤
            M.FY (a.1 + 1)} := by
        ext p
        simp [SY_set]
      rw [heqS]
      exact MeasurableSet.iInter fun a ↦ measurableSet_le
        (((measurable_pi_apply a).comp measurable_fst).sub (measurable_const.mul
          (Real.continuous_sqrt.measurable.comp
            (((measurable_pi_apply a).comp measurable_snd).div_const _))))
        measurable_const
    have hind := M.hindep_XY k _ _
      ⟨SX_set, hSX_m, rfl⟩
      ⟨SY_set, hSY_m, rfl⟩
    have hind' : M.P
        ((fun ω ↦ (fun a ↦ M.FhatX k (a.1 + 1) ω, fun a ↦ M.SigmahatX k ω a a)) ⁻¹' SX_set ∩
         (fun ω ↦ (fun a ↦ M.FhatY k (a.1 + 1) ω, fun a ↦ M.SigmahatY k ω a a)) ⁻¹' SY_set) =
        M.P ((fun ω ↦ (fun a ↦ M.FhatX k (a.1 + 1) ω,
          fun a ↦ M.SigmahatX k ω a a)) ⁻¹' SX_set) *
        M.P ((fun ω ↦ (fun a ↦ M.FhatY k (a.1 + 1) ω,
          fun a ↦ M.SigmahatY k ω a a)) ⁻¹' SY_set) := by
      simpa [Kernel.const_apply] using hind
    rw [Measure.real, Measure.real, Measure.real, ← ENNReal.toReal_mul]
    congr 1
  simpa only [hprod] using hPX_lim.mul hPY_lim

/-- **Theorem 3.1 (`\label{res:CS-between}`, final lower bound)**: under Assumptions 3.1 and 3.2,
for $\alpha \le 1$, the probability that Method 3.1's inner confidence set is contained in the
identified quantile set $\mathcal{T}_X$ has limit inferior at least $1 - \alpha$:
$$\liminf_{k \to \infty} P(\hat{\mathcal{T}}_X \subseteq \mathcal{T}_X) \ge 1 - \alpha.$$ -/
theorem liminf_innerCSBetween_subset {α tildeα tildeβ : ℝ} (hα : α ≤ 1)
    (htildeα0 : 0 < tildeα) (htildeα1 : tildeα < 1)
    (htildeβ0 : 0 < tildeβ) (htildeβ1 : tildeβ < 1)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | tildeα ≤ limitPhiMinX M w} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiMaxY M m ≤ 1 - tildeβ} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiMinX M)) {tildeα} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiMaxY M)) {1 - tildeβ} = 0)
    {E : ℕ → Set M.Ω}
    (hE_sub : ∀ k ω,
      ((∀ a : Fin (M.J - 1), M.FX (a.1 + 1) ≤
        M.FhatX k (a.1 + 1) ω + stdNormalQuantile (1 - tildeα) *
          Real.sqrt (M.SigmahatX k ω a a / M.nX k)) ∧
       (∀ a : Fin (M.J - 1),
        M.FhatY k (a.1 + 1) ω - stdNormalQuantile (1 - tildeβ) *
          Real.sqrt (M.SigmahatY k ω a a / M.nY k) ≤ M.FY (a.1 + 1))) →
      ω ∈ E k) :
    1 - α ≤ Filter.liminf (fun k ↦ M.P.real (E k)) atTop := by
  have hjoint := asymptotic_coverage_innerCSBetween M
    htildeα0 htildeα1 htildeβ0 htildeβ1 hqX hqY hcontX hcontY
  rw [Real.mul_self_sqrt (sub_nonneg.mpr hα)] at hjoint
  rw [← hjoint.liminf_eq]
  refine Filter.liminf_le_liminf (Eventually.of_forall fun k ↦ ?_)
    (Filter.isBoundedUnder_of_eventually_ge (Eventually.of_forall fun _ ↦ measureReal_nonneg))
    (Filter.isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun _ ↦ measureReal_le_one)).isCoboundedUnder_ge
  exact measureReal_mono fun ω hω ↦ hE_sub k ω hω

/-- Direct target-set specialization of **Theorem 3.1**: under Assumptions 3.1 and 3.2, for
$\alpha \le 1$, the inner confidence set `innerCSBetween` of Method 3.1 satisfies
$\liminf_{k \to \infty} P(\hat{\mathcal{T}}_X \subseteq \mathcal{T}_X) \ge 1 - \alpha$. -/
theorem liminf_innerCSBetween_target_subset (M₀ : OrdinalThresholdModel)
    (hJ_eq : M₀.J = M.J)
    (hFX : ∀ c : Fin (M.J - 1), M₀.ordinalCdfX (c.1 + 1) = M.FX (c.1 + 1))
    (hFY : ∀ c : Fin (M.J - 1), M₀.ordinalCdfY (c.1 + 1) = M.FY (c.1 + 1))
    {α tildeα tildeβ : ℝ} (hα : α ≤ 1)
    (htildeα0 : 0 < tildeα) (htildeα1 : tildeα < 1)
    (htildeβ0 : 0 < tildeβ) (htildeβ1 : tildeβ < 1)
    (hqX : (multivariateGaussian 0 M.SigmaX).real {w | tildeα ≤ limitPhiMinX M w} =
      Real.sqrt (1 - α))
    (hqY : (multivariateGaussian 0 M.SigmaY).real {m | limitPhiMaxY M m ≤ 1 - tildeβ} =
      Real.sqrt (1 - α))
    (hcontX : ((multivariateGaussian 0 M.SigmaX).map (limitPhiMinX M)) {tildeα} = 0)
    (hcontY : ((multivariateGaussian 0 M.SigmaY).map (limitPhiMaxY M)) {1 - tildeβ} = 0) :
    1 - α ≤ Filter.liminf (fun k ↦ M.P.real {ω |
      innerCSBetween M₀.J
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatX k j ω + stdNormalQuantile (1 - tildeα) *
            Real.sqrt (M.SigmahatX k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nX k) else 0)
        (fun j ↦ if hj : 1 ≤ j ∧ j ≤ M.J - 1 then
          M.FhatY k j ω - stdNormalQuantile (1 - tildeβ) *
            Real.sqrt (M.SigmahatY k ω ⟨j - 1, by omega⟩ ⟨j - 1, by omega⟩ / M.nY k) else 0) ⊆
      betweenTargetSetX M₀}) atTop := by
  refine liminf_innerCSBetween_subset M hα htildeα0 htildeα1 htildeβ0 htildeβ1
    hqX hqY hcontX hcontY fun k ω hω ↦ ?_
  refine innerCSBetween_subset M₀ (fun j hj1 hjJ ↦ ?_) (fun j hj1 hjJ ↦ ?_)
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := hω.1 ⟨j - 1, by omega⟩
    rw [hidx] at h1
    have heq : M₀.ordinalCdfX j = M.FX j := by
      calc M₀.ordinalCdfX j = M₀.ordinalCdfX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FX ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFX _
        _ = M.FX j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩
  · have hidx : (⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1 = j := by simp; omega
    have h1 := hω.2 ⟨j - 1, by omega⟩
    rw [hidx] at h1
    have heq : M₀.ordinalCdfY j = M.FY j := by
      calc M₀.ordinalCdfY j = M₀.ordinalCdfY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := by
            rw [hidx]
        _ = M.FY ((⟨j - 1, by omega⟩ : Fin (M.J - 1)).1 + 1) := hFY _
        _ = M.FY j := by rw [hidx]
    rw [dite_eq_left, heq]
    · exact h1
    · exact ⟨hj1, by omega⟩

/-- Boundary remark of Theorem 3.1 (lines 1603–1605): when $\Sigma_{X, jj} = 0$ and
$\hat{F}_X(j) = F_X(j)$ almost surely, the upper confidence limit $\hat{C}^U_{X(j)} = F_X(j) +
z_{1 - \tilde{\alpha}} \sqrt{\hat{\Sigma}_{X, jj} / n_X}$ covers $F_X(j)$ with probability $1$
whenever $\hat{\Sigma}_{X, jj} \ge 0$ and $z_{1 - \tilde{\alpha}} \ge 0$. -/
theorem zero_variance_upper_limit_covers {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {FXj : ℝ} {FhatXj SigmahatXjj : Ω → ℝ} {nX : ℕ} {z : ℝ}
    (hz : 0 ≤ z)
    (hae_F : ∀ᵐ ω ∂P, FhatXj ω = FXj)
    (hae_S : ∀ᵐ ω ∂P, 0 ≤ SigmahatXjj ω) :
    P.real {ω | FXj ≤ FhatXj ω + z * Real.sqrt (SigmahatXjj ω / nX)} = 1 := by
  have hae : ∀ᵐ ω ∂P, ω ∈ {ω | FXj ≤ FhatXj ω + z * Real.sqrt (SigmahatXjj ω / nX)} := by
    filter_upwards [hae_F, hae_S] with ω hF hS
    rw [hF]
    have hnonneg : 0 ≤ z * Real.sqrt (SigmahatXjj ω / nX) :=
      mul_nonneg hz (Real.sqrt_nonneg _)
    linarith
  have huniv : P {ω | FXj ≤ FhatXj ω + z * Real.sqrt (SigmahatXjj ω / nX)} = 1 := by
    rw [← measure_univ (μ := P)]
    exact measure_congr (Filter.eventuallyEqSet_univ.mpr hae)
  rw [Measure.real, huniv, ENNReal.toReal_one]

end CoverageTheorems

end

end Papers.arxiv_2501_05338
