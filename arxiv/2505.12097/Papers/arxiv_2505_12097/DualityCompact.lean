module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12097.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Convex.Conjugate
public import PaperLib.MeasureTheory.Measure.SignedRieszMarkov

import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Compact
import TauCeti.MeasureTheory.OptimalTransport.Duality.Basic
import TauCeti.Topology.ContinuousMap.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Proximal Optimal Transport Divergences: Weak Duality and Compact Strong Duality

This file establishes general weak duality, concavity of the dual variational objective, and
strong duality for proximal optimal transport KL divergences on compact metric spaces with
continuous ground costs via Fenchel-Moreau biconjugation and the signed Riesz-Markov-Kakutani
representation theorem.

## Main declarations

- `dualObj_le_transportCost_add_klDiv_of_integrable`, `dualObj_le_proxKLDiv_of_bounded`,
  `dualObj_le_proxKLDiv_of_bcf`, `dualSupBounded_le_proxKLDiv`,
  `dualObj_le_of_dualAdmissibleReal`: General weak duality inequalities between the variational
  dual objective and `proxKLDiv`.
- `dualObj_concave`: Concavity of the dual objective in `(φ, ψ)` via Hölder's inequality.
- `dualSupCompact`, `exists_dual_maximizer_compact`: Attainment of the dual supremum on compact
  metric spaces by a conjugate pair of `c`-concave and `c̄`-concave continuous potentials
  (Lemma C.1).
- `dualityF`, `dualityF_convex`, `convex_epigraph_dualityF`, `dualityF_lipschitz`,
  `dualityF_continuous`, `dualityF_lowerSemicontinuous`, `rieszPairing`, `dualityF_biconjugate`:
  Convexity, 1-Lipschitz continuity, lower semicontinuity, and Fenchel-Moreau biconjugate
  identity for `F(p) = -dualSupCompact (c - p)` (Lemma C.2).
- `dualityF_conjugate_eq`, `dualityF_biconjugate_zero_eq_neg_proxKLDiv`,
  `proxKLDiv_eq_dualSupCompact`, `proxKLDiv_eq_dualSupBounded_compact`: Explicit computation of
  `F*` and `F**(0)` (Proposition C.3) and compact strong duality.

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Section 3.1-3.2 and Appendix C.1: weak duality and concavity of `dualObj`.
  - Appendix C.1, Lemma C.1 (`\label{lem:maxDP}`): `dualSupCompact`,
    `exists_dual_maximizer_compact`.
  - Appendix C.1, eq. `\label{eq:Fmap.definition}` and Lemma C.2 (`\label{lem:Fmap.lsc.convex}`):
    `dualityF`, `dualityF_convex`, `dualityF_lowerSemicontinuous`, `dualityF_biconjugate`.
  - Appendix C.1, Proposition C.3 (`\label{prop:LTcomputation}`): `dualityF_conjugate_eq`,
    `dualityF_biconjugate_zero_eq_neg_proxKLDiv`, `proxKLDiv_eq_dualSupCompact`,
    `proxKLDiv_eq_dualSupBounded_compact`.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology

namespace Papers.arxiv_2505_12097

section WeakDuality

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem dualAdmissible_to_dualFeasible {c : X × Y → ℝ≥0∞} {φ : X → ℝ} {ψ : Y → ℝ}
    (h : DualAdmissible c φ ψ) :
    TauCeti.DualFeasible (fun z ↦ (c z : EReal)) φ ψ := by
  rw [dualAdmissible_iff] at h
  rw [TauCeti.dualFeasible_iff]
  intro x y
  simpa [EReal.coe_add] using h x y

/-- **General weak duality (integrable potentials)**: for any intermediate probability measure `R`
with `Integrable ψ R` and admissible `(φ, ψ)`, the dual objective is bounded above by the sum of
the Kantorovich transport cost `T_c(P, R)` and `ε · KL(R ‖ Q)`. -/
theorem dualObj_le_transportCost_add_klDiv_of_integrable
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure Q]
    (R : Measure Y) [IsProbabilityMeasure R]
    {φ : X → ℝ} {ψ : Y → ℝ} (hφ : Integrable φ P) (hψ : Integrable ψ R)
    (hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q)
    (hadm : DualAdmissible c φ ψ) :
    ENNReal.ofReal (dualObj ε P Q φ ψ) ≤
      TauCeti.transportCost c P R + (ε : ℝ≥0∞) * klDiv R Q := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hsplit : dualObj ε P Q φ ψ =
      TauCeti.kantorovichDualValue P R φ ψ +
        (ε : ℝ) * ((∫ y, -(ψ y) / (ε : ℝ) ∂R) -
          Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) := by
    rw [dualObj_def, TauCeti.kantorovichDualValue_def, integral_div, integral_neg]
    field_simp [hεr.ne']
    ring
  rw [hsplit]
  refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
  · exact (dualAdmissible_to_dualFeasible hadm).ofReal_kantorovichDualValue_le_transportCost hφ hψ
  · rw [ENNReal.ofReal_mul (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal]
    have hψ_div : Integrable (fun y ↦ -(ψ y) / (ε : ℝ)) R := hψ.neg.div_const (ε : ℝ)
    have hkl := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hψ_div hψ_exp
    gcongr

/-- **General weak duality (bounded measurable potentials)**: for any measurable bounded
admissible pair `(φ, ψ)`, `ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q`. -/
theorem dualObj_le_proxKLDiv_of_bounded
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ : X → ℝ} {ψ : Y → ℝ}
    (hφm : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C)
    (hψm : Measurable ψ) (hψb : ∃ C, ∀ y, |ψ y| ≤ C)
    (hadm : DualAdmissible c φ ψ) :
    ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  obtain ⟨Cφ, hCφ⟩ := hφb
  obtain ⟨Cψ, hCψ⟩ := hψb
  have hφ : Integrable φ P :=
    Integrable.of_bound hφm.aestronglyMeasurable Cφ (Filter.Eventually.of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using hCφ x)
  have hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_neg.div_const (ε : ℝ))).measurable.comp hψm
        |>.aestronglyMeasurable)
      (Real.exp (Cψ / (ε : ℝ))) (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hεr.le)
    exact (neg_le_abs (ψ y)).trans (hCψ y)
  rw [proxKLDiv_def, proxCostOTDiv_def, le_proxOTDiv_iff]
  intro R
  have hψR : Integrable ψ (R : Measure Y) :=
    Integrable.of_bound hψm.aestronglyMeasurable Cψ (Filter.Eventually.of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using hCψ y)
  exact dualObj_le_transportCost_add_klDiv_of_integrable hε (R : Measure Y) hφ hψR hψ_exp hadm

/-- **General weak duality (bounded continuous potentials)**: for any `(φ, ψ) ∈ C_b(X) × C_b(Y)`
admissible for `c`, `ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q`. -/
theorem dualObj_le_proxKLDiv_of_bcf
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {c : X × Y → ℝ≥0∞} {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    (φ : X →ᵇ ℝ) (ψ : Y →ᵇ ℝ) (hadm : DualAdmissible c φ ψ) :
    ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv c ε P Q := by
  refine dualObj_le_proxKLDiv_of_bounded hε φ.continuous.measurable
    ⟨‖φ‖, fun x ↦ by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm x⟩
    ψ.continuous.measurable
    ⟨‖ψ‖, fun y ↦ by simpa [Real.norm_eq_abs] using ψ.norm_coe_le_norm y⟩
    hadm

/-- **Weak duality for the bounded-continuous dual supremum**:
`dualSupBounded c ε P Q ≤ proxKLDiv c ε P Q`. -/
theorem dualSupBounded_le_proxKLDiv
    [TopologicalSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [OpensMeasurableSpace Y]
    (c : X × Y → ℝ≥0∞) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    dualSupBounded c ε P Q ≤ proxKLDiv c ε P Q := by
  rw [dualSupBounded_def]
  exact iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ dualObj_le_proxKLDiv_of_bcf hε φ ψ hadm

/-- **Weak duality for real-valued nonnegative costs**: if `c : X × Y → ℝ` satisfies `0 ≤ c` and
`(φ, ψ)` is bounded measurable and `DualAdmissibleReal c φ ψ`, then
`ENNReal.ofReal (dualObj ε P Q φ ψ) ≤ proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q`. -/
theorem dualObj_le_of_dualAdmissibleReal
    {c : X × Y → ℝ} (hc : ∀ z, 0 ≤ c z) {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ : X → ℝ} {ψ : Y → ℝ}
    (hφm : Measurable φ) (hφb : ∃ C, ∀ x, |φ x| ≤ C)
    (hψm : Measurable ψ) (hψb : ∃ C, ∀ y, |ψ y| ≤ C)
    (hadm : DualAdmissibleReal c φ ψ) :
    ENNReal.ofReal (dualObj ε P Q φ ψ) ≤
      proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q :=
  dualObj_le_proxKLDiv_of_bounded hε hφm hφb hψm hψb ((dualAdmissible_ofReal_iff hc φ ψ).2 hadm)

end WeakDuality

section Concavity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem integral_exp_pos' {Q : Measure Y} [IsProbabilityMeasure Q]
    {g : Y → ℝ} (hg : Integrable (fun y ↦ Real.exp (g y)) Q) :
    0 < ∫ y, Real.exp (g y) ∂Q := by
  rw [integral_pos_iff_support_of_nonneg (fun y ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun y ↦ Real.exp (g y)) = Set.univ := by
    ext y
    simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

/-- Log-exponential convexity via Hölder's inequality: for `t ∈ [0, 1]` and exp-integrable
functions `g₀, g₁`,
`log ∫ exp ((1 - t) g₀ + t g₁) dQ ≤ (1 - t) log ∫ exp g₀ dQ + t log ∫ exp g₁ dQ`. -/
private theorem log_integral_exp_convex {Q : Measure Y} [IsProbabilityMeasure Q]
    {g₀ g₁ : Y → ℝ}
    (hg₀ : Integrable (fun y ↦ Real.exp (g₀ y)) Q)
    (hg₁ : Integrable (fun y ↦ Real.exp (g₁ y)) Q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.log (∫ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) ∂Q) ≤
      (1 - t) * Real.log (∫ y, Real.exp (g₀ y) ∂Q) +
        t * Real.log (∫ y, Real.exp (g₁ y) ∂Q) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have h1t : 0 < 1 - t := sub_pos.mpr ht1'
  have hpq : Real.HolderConjugate (1 / (1 - t)) (1 / t) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div h1t]; linarith
    · field_simp [h1t.ne', ht0'.ne']; ring
  have hconv_pt : ∀ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) ≤
      (1 - t) * Real.exp (g₀ y) + t * Real.exp (g₁ y) := fun y ↦ by
    have h := convexOn_exp.2 (Set.mem_univ (g₀ y)) (Set.mem_univ (g₁ y)) h1t.le ht0 (by ring)
    simpa [smul_eq_mul] using h
  have hmeas0 : AEMeasurable (fun y ↦ Real.exp (g₀ y)) Q := hg₀.aemeasurable
  have hmeas1 : AEMeasurable (fun y ↦ Real.exp (g₁ y)) Q := hg₁.aemeasurable
  have hcomb_pt : ∀ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) =
      Real.exp (g₀ y) ^ (1 - t) * Real.exp (g₁ y) ^ t := fun y ↦ by
    rw [Real.exp_add, ← Real.exp_mul, ← Real.exp_mul, mul_comm (g₀ y), mul_comm (g₁ y)]
  have hcomb_int : Integrable (fun y ↦ Real.exp ((1 - t) * g₀ y + t * g₁ y)) Q := by
    refine Integrable.mono' ((hg₀.const_mul (1 - t)).add (hg₁.const_mul t)) ?_ ?_
    · have : (fun y ↦ Real.exp ((1 - t) * g₀ y + t * g₁ y)) =
          fun y ↦ Real.exp (g₀ y) ^ (1 - t) * Real.exp (g₁ y) ^ t := funext hcomb_pt
      rw [this]
      exact ((hmeas0.pow_const (1 - t)).mul (hmeas1.pow_const t)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact hconv_pt y
  have hpos_comb : 0 < ∫ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) ∂Q := integral_exp_pos' hcomb_int
  have hpos0 : 0 < ∫ y, Real.exp (g₀ y) ∂Q := integral_exp_pos' hg₀
  have hpos1 : 0 < ∫ y, Real.exp (g₁ y) ∂Q := integral_exp_pos' hg₁
  have hholder_enn :
      ∫⁻ y, ENNReal.ofReal (Real.exp ((1 - t) * g₀ y + t * g₁ y)) ∂Q ≤
        (∫⁻ y, ENNReal.ofReal (Real.exp (g₀ y)) ∂Q) ^ (1 - t) *
          (∫⁻ y, ENNReal.ofReal (Real.exp (g₁ y)) ∂Q) ^ t := by
    let f : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (g₀ y)) ^ (1 - t)
    let g : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (g₁ y)) ^ t
    have hfg : ∀ y, ENNReal.ofReal (Real.exp ((1 - t) * g₀ y + t * g₁ y)) = (f * g) y := fun y ↦ by
      simp only [Pi.mul_apply, f, g, hcomb_pt y]
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Real.exp_pos _).le _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
        ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
    have hfp : ∀ y, f y ^ (1 / (1 - t)) = ENNReal.ofReal (Real.exp (g₀ y)) := fun y ↦ by
      dsimp [f]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel h1t.ne', ENNReal.rpow_one]
    have hgq : ∀ y, g y ^ (1 / t) = ENNReal.ofReal (Real.exp (g₁ y)) := fun y ↦ by
      dsimp [g]
      rw [← ENNReal.rpow_mul, mul_one_div_cancel ht0'.ne', ENNReal.rpow_one]
    have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq Q hpq
      (hmeas0.ennreal_ofReal.pow_const (1 - t)) (hmeas1.ennreal_ofReal.pow_const t)
    calc ∫⁻ y, ENNReal.ofReal (Real.exp ((1 - t) * g₀ y + t * g₁ y)) ∂Q
        = ∫⁻ y, (f * g) y ∂Q := lintegral_congr hfg
      _ ≤ (∫⁻ y, f y ^ (1 / (1 - t)) ∂Q) ^ (1 / (1 / (1 - t))) *
            (∫⁻ y, g y ^ (1 / t) ∂Q) ^ (1 / (1 / t)) := hle
      _ = (∫⁻ y, ENNReal.ofReal (Real.exp (g₀ y)) ∂Q) ^ (1 - t) *
            (∫⁻ y, ENNReal.ofReal (Real.exp (g₁ y)) ∂Q) ^ t := by
          rw [lintegral_congr hfp, lintegral_congr hgq, one_div_one_div, one_div_one_div]
  have hholder_real :
      ∫ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) ∂Q ≤
        (∫ y, Real.exp (g₀ y) ∂Q) ^ (1 - t) * (∫ y, Real.exp (g₁ y) ∂Q) ^ t := by
    have hL := ofReal_integral_eq_lintegral_ofReal hcomb_int
      (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
    have hR0 := ofReal_integral_eq_lintegral_ofReal hg₀
      (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
    have hR1 := ofReal_integral_eq_lintegral_ofReal hg₁
      (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
    rw [← hL, ← hR0, ← hR1, ENNReal.ofReal_rpow_of_pos hpos0,
      ENNReal.ofReal_rpow_of_pos hpos1,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hpos0.le _)] at hholder_enn
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hpos0.le _)
      (Real.rpow_nonneg hpos1.le _))).mp hholder_enn
  calc Real.log (∫ y, Real.exp ((1 - t) * g₀ y + t * g₁ y) ∂Q)
      ≤ Real.log ((∫ y, Real.exp (g₀ y) ∂Q) ^ (1 - t) * (∫ y, Real.exp (g₁ y) ∂Q) ^ t) :=
        Real.log_le_log hpos_comb hholder_real
    _ = (1 - t) * Real.log (∫ y, Real.exp (g₀ y) ∂Q) +
          t * Real.log (∫ y, Real.exp (g₁ y) ∂Q) := by
        rw [Real.log_mul (Real.rpow_pos_of_pos hpos0 _).ne' (Real.rpow_pos_of_pos hpos1 _).ne',
          Real.log_rpow hpos0, Real.log_rpow hpos1]

/-- **Concavity of the dual variational objective** in `(φ, ψ)` for `ε > 0`. -/
theorem dualObj_concave {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure Q]
    {φ₀ φ₁ : X → ℝ} {ψ₀ ψ₁ : Y → ℝ}
    (hφ₀ : Integrable φ₀ P) (hφ₁ : Integrable φ₁ P)
    (hψ₀ : Integrable (fun y ↦ Real.exp (-(ψ₀ y) / (ε : ℝ))) Q)
    (hψ₁ : Integrable (fun y ↦ Real.exp (-(ψ₁ y) / (ε : ℝ))) Q)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * dualObj ε P Q φ₀ ψ₀ + t * dualObj ε P Q φ₁ ψ₁ ≤
      dualObj ε P Q ((1 - t) • φ₀ + t • φ₁) ((1 - t) • ψ₀ + t • ψ₁) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  rw [dualObj_def, dualObj_def, dualObj_def]
  have hφ_int : ∫ x, ((1 - t) • φ₀ + t • φ₁) x ∂P =
      (1 - t) * (∫ x, φ₀ x ∂P) + t * (∫ x, φ₁ x ∂P) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [integral_add (hφ₀.const_mul _) (hφ₁.const_mul _),
      integral_const_mul, integral_const_mul]
  have hψ_arg : ∀ y, -(((1 - t) • ψ₀ + t • ψ₁) y) / (ε : ℝ) =
      (1 - t) * (-(ψ₀ y) / (ε : ℝ)) + t * (-(ψ₁ y) / (ε : ℝ)) := fun y ↦ by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hφ_int]
  simp_rw [hψ_arg]
  have hlog := log_integral_exp_convex hψ₀ hψ₁ ht0 ht1
  nlinarith

end Concavity

section CompactDefs

variable {X Y : Type*}
  [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]

/-- The dual variational supremum over continuous potentials `(φ, ψ) ∈ C(X, ℝ) × C(Y, ℝ)`
satisfying `φ(x) + ψ(y) ≤ c(x, y)` on compact spaces `X, Y`. -/
noncomputable def dualSupCompact (c : C(X × Y, ℝ)) (ε : ℝ≥0)
    (P : Measure X) (Q : Measure Y) : ℝ :=
  sSup {r : ℝ | ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
    DualAdmissibleReal c φ ψ ∧ dualObj ε P Q φ ψ = r}

theorem dualSupCompact_def (c : C(X × Y, ℝ)) (ε : ℝ≥0) (P : Measure X) (Q : Measure Y) :
    dualSupCompact c ε P Q =
      sSup {r : ℝ | ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
        DualAdmissibleReal c φ ψ ∧ dualObj ε P Q φ ψ = r} := by
  rfl

/-- The perturbation functional `F(p) = -dualSupCompact (c - p) ε P Q` on `C(X × Y, ℝ)`
(eq. `\eqref{eq:Fmap.definition}` of Appendix C.1). -/
noncomputable def dualityF (c : C(X × Y, ℝ)) (ε : ℝ≥0)
    (P : Measure X) (Q : Measure Y) (p : C(X × Y, ℝ)) : ℝ :=
  -dualSupCompact (c - p) ε P Q

theorem dualityF_def (c : C(X × Y, ℝ)) (ε : ℝ≥0)
    (P : Measure X) (Q : Measure Y) (p : C(X × Y, ℝ)) :
    dualityF c ε P Q p = -dualSupCompact (c - p) ε P Q := by
  rfl

end CompactDefs

section CompactAttainment

private theorem nonempty_of_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set α)]
  exact one_ne_zero (measure_univ (μ := μ) ▸ h0)

private theorem bddBelow_cost_sub {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] (c : C(X × Y, ℝ)) (φ : C(X, ℝ)) (y : Y) :
    BddBelow (Set.range fun x : X ↦ c (x, y) - φ x) := by
  have hcont : Continuous fun x : X ↦ c (x, y) - φ x :=
    (c.continuous.comp (continuous_id.prodMk continuous_const)).sub φ.continuous
  exact (isCompact_univ.image hcont).bddBelow.mono (by rintro _ ⟨x, rfl⟩; exact ⟨x, trivial, rfl⟩)

private theorem bddBelow_cost_sub_symm {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [CompactSpace Y] (c : C(X × Y, ℝ)) (ψ : C(Y, ℝ)) (x : X) :
    BddBelow (Set.range fun y : Y ↦ c (x, y) - ψ y) := by
  have hcont : Continuous fun y : Y ↦ c (x, y) - ψ y :=
    (c.continuous.comp (continuous_const.prodMk continuous_id)).sub ψ.continuous
  exact (isCompact_univ.image hcont).bddBelow.mono (by rintro _ ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩)

private theorem continuous_exp_div {Y : Type*} [TopologicalSpace Y] (ε : ℝ≥0) (ψ : C(Y, ℝ)) :
    Continuous fun y ↦ Real.exp (-(ψ y) / (ε : ℝ)) :=
  Real.continuous_exp.comp ((continuous_neg.comp ψ.continuous).div_const (ε : ℝ))

private theorem ciInf_add_const' {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : BddBelow (Set.range f))
    (a : ℝ) : (⨅ i, (f i + a)) = (⨅ i, f i) + a := by
  have hbdd : BddBelow (Set.range fun i ↦ f i + a) := by
    obtain ⟨m, hm⟩ := hf
    exact ⟨m + a, by rintro _ ⟨j, rfl⟩; linarith [hm ⟨j, rfl⟩]⟩
  refine le_antisymm ?_ (le_ciInf fun i ↦ add_le_add_left (ciInf_le hf i) a)
  have h1 : (⨅ i, (f i + a)) - a ≤ ⨅ i, f i :=
    le_ciInf fun i ↦ by linarith [ciInf_le hbdd i]
  linarith

private theorem ciInf_sub_const' {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hf : BddBelow (Set.range f))
    (a : ℝ) : (⨅ i, (f i - a)) = (⨅ i, f i) - a := by
  simpa [sub_eq_add_neg] using ciInf_add_const' hf (-a)

private theorem ciInf_sub_dist_le {ι : Type*} [Nonempty ι] {f g : ι → ℝ} {C : ℝ}
    (hf : BddBelow (Set.range f)) (hg : BddBelow (Set.range g))
    (hfg : ∀ i, |f i - g i| ≤ C) :
    |(⨅ i, f i) - (⨅ i, g i)| ≤ C := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have h : (⨅ i, g i) - C ≤ ⨅ i, f i :=
      le_ciInf fun i ↦
        (sub_le_sub_right (ciInf_le hg i) C).trans (by linarith [(abs_le.mp (hfg i)).1])
    linarith
  · have h : (⨅ i, f i) - C ≤ ⨅ i, g i :=
      le_ciInf fun i ↦
        (sub_le_sub_right (ciInf_le hf i) C).trans (by linarith [(abs_le.mp (hfg i)).2])
    linarith

private theorem tendsto_eval_of_tendsto_continuousMap {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {f : ℕ → C(K, ℝ)} {g : C(K, ℝ)}
    (hf : Tendsto f atTop (𝓝 g)) (x : K) :
    Tendsto (fun k ↦ f k x) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_atTop] at hf ⊢
  intro δ hδ
  obtain ⟨N, hN⟩ := hf δ hδ
  exact ⟨N, fun k hk ↦ (ContinuousMap.dist_apply_le_dist x).trans_lt (hN k hk)⟩

variable {X Y : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def cTransformCont (c : C(X × Y, ℝ)) (φ : C(X, ℝ)) :
    C(Y, ℝ) :=
  ⟨fun y ↦ ⨅ x : X, (c (x, y) - φ x),
    (TauCeti.uniformContinuous_iInf_sub_of_uniformContinuous
      (CompactSpace.uniformContinuous_of_continuous c.continuous)
      (bddBelow_cost_sub c φ)).continuous⟩

private noncomputable def cTransformSymmCont (c : C(X × Y, ℝ)) (ψ : C(Y, ℝ)) :
    C(X, ℝ) :=
  ⟨fun x ↦ ⨅ y : Y, (c (x, y) - ψ y),
    (TauCeti.uniformContinuous_iInf_sub_of_uniformContinuous
      (c := fun p : Y × X ↦ c (p.2, p.1))
      (CompactSpace.uniformContinuous_of_continuous (c.continuous.comp continuous_swap))
      (bddBelow_cost_sub_symm c ψ)).continuous⟩

private theorem dualObj_le_bound_of_cost_le {c : C(X × Y, ℝ)} {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {M : ℝ} (hM : ∀ z, c z ≤ M) {φ : C(X, ℝ)} {ψ : C(Y, ℝ)}
    (hadm : DualAdmissibleReal c φ ψ) :
    dualObj ε P Q φ ψ ≤ M := by
  rw [dualAdmissibleReal_iff] at hadm
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have hφ_int : Integrable φ P := φ.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hψ_exp : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q :=
    (continuous_exp_div ε ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hstep : ∀ y : Y, (∫ x, φ x ∂P) + ψ y ≤ M := fun y ↦ by
    have h2 : ∫ x, φ x ∂P ≤ ∫ _x : X, (M - ψ y) ∂P :=
      integral_mono hφ_int (integrable_const _) fun x ↦ by linarith [hadm x y, hM (x, y)]
    rw [integral_const, probReal_univ, one_smul] at h2
    linarith
  have hint_ge : Real.exp (((∫ x, φ x ∂P) - M) / (ε : ℝ)) ≤
      ∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q := by
    have h := integral_mono
      (integrable_const (Real.exp (((∫ x, φ x ∂P) - M) / (ε : ℝ)))) hψ_exp fun y ↦
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith [hstep y]) hεr.le)
    simpa [integral_const, probReal_univ] using h
  have hlog : ((∫ x, φ x ∂P) - M) / (ε : ℝ) ≤
      Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q) := by
    calc ((∫ x, φ x ∂P) - M) / (ε : ℝ)
        = Real.log (Real.exp (((∫ x, φ x ∂P) - M) / (ε : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q) :=
          Real.log_le_log (Real.exp_pos _) hint_ge
  rw [dualObj_def]
  have hmul : (∫ x, φ x ∂P) - M ≤ (ε : ℝ) * Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q) := by
    rwa [div_le_iff₀' hεr] at hlog
  linarith

private theorem dualObj_set_nonempty_bddAbove (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    let S := {r : ℝ | ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
      DualAdmissibleReal c φ ψ ∧ dualObj ε P Q φ ψ = r}
    S.Nonempty ∧ BddAbove S := by
  constructor
  · refine ⟨dualObj ε P Q (ContinuousMap.const X (-‖c‖)) (ContinuousMap.const Y 0),
      ContinuousMap.const X (-‖c‖), ContinuousMap.const Y 0, ?_, rfl⟩
    rw [dualAdmissibleReal_iff]
    intro x y
    simp only [ContinuousMap.const_apply, add_zero]
    have h := ContinuousMap.norm_coe_le_norm c (x, y)
    rw [Real.norm_eq_abs] at h
    linarith [neg_abs_le (c (x, y))]
  · refine ⟨‖c‖, ?_⟩
    rintro _ ⟨φ, ψ, hadm, rfl⟩
    refine dualObj_le_bound_of_cost_le hε (fun z ↦ ?_) hadm
    have h := ContinuousMap.norm_coe_le_norm c z
    rw [Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h

private theorem abs_exp_sub_exp_le {a b B : ℝ} (ha : a ≤ B) (hb : b ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have hstep : ∀ u v : ℝ, u ≤ v → v ≤ B → Real.exp v - Real.exp u ≤ Real.exp B * (v - u) := by
    intro u v huv hvB
    have h1 : (u - v + 1) * Real.exp v ≤ Real.exp (u - v) * Real.exp v :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u - v)) (Real.exp_pos v).le
    rw [← Real.exp_add, sub_add_cancel] at h1
    have h2 : Real.exp v - Real.exp u ≤ Real.exp v * (v - u) := by nlinarith
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hvB) (sub_nonneg.mpr huv))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hab)), neg_sub,
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hstep a b hab hb
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hba)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hstep b a hba ha

private theorem continuous_dualObj_compact {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    Continuous (fun p : C(X, ℝ) × C(Y, ℝ) ↦ dualObj ε P Q p.1 p.2) := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  have h1 : Continuous (fun φ : C(X, ℝ) ↦ ∫ x, φ x ∂P) := by
    rw [Metric.continuous_iff]
    intro φ δ hδ
    refine ⟨δ, hδ, fun φ' hφ' ↦ ?_⟩
    have hφ_int : Integrable φ P :=
      φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hφ'_int : Integrable φ' P :=
      φ'.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [Real.dist_eq, ← integral_sub hφ'_int hφ_int]
    calc |∫ x, (φ' x - φ x) ∂P|
        ≤ ∫ x, |φ' x - φ x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _x : X, dist φ' φ ∂P := integral_mono (hφ'_int.sub hφ_int).abs (integrable_const _)
          fun x ↦ by
            simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist x (f := φ') (g := φ)
      _ = dist φ' φ := by rw [integral_const, probReal_univ, one_smul]
      _ < δ := hφ'
  have h2 : Continuous (fun ψ : C(Y, ℝ) ↦ ∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q) := by
    rw [Metric.continuous_iff]
    intro ψ δ hδ
    let R := ‖ψ‖ + 1
    let M := Real.exp (R / (ε : ℝ)) / (ε : ℝ)
    have hMpos : 0 < M := div_pos (Real.exp_pos _) hεr
    refine ⟨min 1 (δ / (2 * M)), lt_min one_pos (div_pos hδ (by positivity)), fun ψ' hψ' ↦ ?_⟩
    have hψ'_lt1 : dist ψ' ψ < 1 := lt_of_lt_of_le hψ' (min_le_left _ _)
    have hψ'_lt : dist ψ' ψ < δ / (2 * M) := lt_of_lt_of_le hψ' (min_le_right _ _)
    have h_int : Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q :=
      (continuous_exp_div ε ψ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_int' : Integrable (fun y ↦ Real.exp (-(ψ' y) / (ε : ℝ))) Q :=
      (continuous_exp_div ε ψ').integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlip : ∀ y : Y,
        |Real.exp (-(ψ' y) / (ε : ℝ)) - Real.exp (-(ψ y) / (ε : ℝ))| ≤ M * dist ψ' ψ := fun y ↦ by
      have hdist_y : |ψ' y - ψ y| ≤ dist ψ' ψ := by
        simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist y (f := ψ') (g := ψ)
      have hnorm_y : |ψ y| ≤ ‖ψ‖ := by
        simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm ψ y
      have hbd1 : -(ψ y) / (ε : ℝ) ≤ R / (ε : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [(abs_le.mp hnorm_y).1]) hεr.le
      have hbd2 : -(ψ' y) / (ε : ℝ) ≤ R / (ε : ℝ) :=
        div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp hnorm_y).1, (abs_le.mp hdist_y).1]) hεr.le
      have hexp := abs_exp_sub_exp_le hbd2 hbd1
      have hab_eq : |-(ψ' y) / (ε : ℝ) - -(ψ y) / (ε : ℝ)| = |ψ' y - ψ y| / (ε : ℝ) := by
        have : -(ψ' y) / (ε : ℝ) - -(ψ y) / (ε : ℝ) = -((ψ' y - ψ y) / (ε : ℝ)) := by ring
        rw [this, abs_neg, abs_div, abs_of_pos hεr]
      calc |Real.exp (-(ψ' y) / (ε : ℝ)) - Real.exp (-(ψ y) / (ε : ℝ))|
          ≤ Real.exp (R / (ε : ℝ)) * (|ψ' y - ψ y| / (ε : ℝ)) := by rwa [hab_eq] at hexp
        _ = M * |ψ' y - ψ y| := by dsimp [M]; ring
        _ ≤ M * dist ψ' ψ := mul_le_mul_of_nonneg_left hdist_y hMpos.le
    rw [Real.dist_eq, ← integral_sub h_int' h_int]
    calc |∫ y, (Real.exp (-(ψ' y) / (ε : ℝ)) - Real.exp (-(ψ y) / (ε : ℝ))) ∂Q|
        ≤ ∫ y, |Real.exp (-(ψ' y) / (ε : ℝ)) - Real.exp (-(ψ y) / (ε : ℝ))| ∂Q :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y : Y, (M * dist ψ' ψ) ∂Q :=
          integral_mono (h_int'.sub h_int).abs (integrable_const _) hlip
      _ = M * dist ψ' ψ := by rw [integral_const, probReal_univ, one_smul]
      _ < M * (δ / (2 * M)) := mul_lt_mul_of_pos_left hψ'_lt hMpos
      _ = δ / 2 := by field_simp [hMpos.ne']
      _ < δ := half_lt_self hδ
  have hlog_cont : Continuous (fun ψ : C(Y, ℝ) ↦
      Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) :=
    Continuous.log h2 fun ψ ↦ (integral_exp_pos'
      ((continuous_exp_div ε ψ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).ne'
  have heq : (fun p : C(X, ℝ) × C(Y, ℝ) ↦ dualObj ε P Q p.1 p.2) =
      fun p ↦ (∫ x, p.1 x ∂P) - (ε : ℝ) * Real.log (∫ y, Real.exp (-(p.2 y) / (ε : ℝ)) ∂Q) := by
    ext p; rw [dualObj_def]
  rw [heq]
  exact (h1.comp continuous_fst).sub (continuous_const.mul (hlog_cont.comp continuous_snd))

/-- **Lemma C.1 (`lem:maxDP`)**: On compact metric spaces `X, Y` with continuous cost `c` and
`ε > 0`, the dual supremum `dualSupCompact c ε P Q` is attained by a pair `(φ*, ψ*)` of continuous
potentials that are mutual `c`- and `c̄`-transforms of one another. -/
theorem exists_dual_maximizer_compact
    (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
      DualAdmissibleReal c φ ψ ∧
      IsGreatest {r : ℝ | ∃ (φ' : C(X, ℝ)) (ψ' : C(Y, ℝ)),
        DualAdmissibleReal c φ' ψ' ∧ dualObj ε P Q φ' ψ' = r} (dualObj ε P Q φ ψ) ∧
      dualObj ε P Q φ ψ = dualSupCompact c ε P Q ∧
      (∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) ∧
      (∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) := by
  have : Nonempty X := nonempty_of_prob P
  have : Nonempty Y := nonempty_of_prob Q
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let S := {r : ℝ | ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
    DualAdmissibleReal c φ ψ ∧ dualObj ε P Q φ ψ = r}
  obtain ⟨hSne, hSbdd⟩ := dualObj_set_nonempty_bddAbove c hε P Q
  have hex_seq : ∀ n : ℕ, ∃ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
      DualAdmissibleReal c φ ψ ∧
      dualSupCompact c ε P Q - 1 / ((n : ℝ) + 1) < dualObj ε P Q φ ψ := fun n ↦ by
    have hlt : dualSupCompact c ε P Q - 1 / ((n : ℝ) + 1) < sSup S := by
      rw [dualSupCompact_def]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    obtain ⟨r, ⟨φ, ψ, hadm, rfl⟩, hr⟩ := exists_lt_of_lt_csSup hSne hlt
    exact ⟨φ, ψ, hadm, hr⟩
  choose φ₀ ψ₀ hadm₀ hval₀ using hex_seq
  -- Apply double c-transform and shift so φ_n(x₀) = 0
  let ψ₁ : ℕ → C(Y, ℝ) := fun n ↦ cTransformCont c (φ₀ n)
  let φ₁ : ℕ → C(X, ℝ) := fun n ↦ cTransformSymmCont c (ψ₁ n)
  let φn : ℕ → C(X, ℝ) := fun n ↦ φ₁ n - ContinuousMap.const X (φ₁ n x₀)
  let ψn : ℕ → C(Y, ℝ) := fun n ↦ ψ₁ n + ContinuousMap.const Y (φ₁ n x₀)
  have hψ₁_ge : ∀ n y, ψ₀ n y ≤ ψ₁ n y := fun n y ↦
    le_ciInf fun x ↦ by linarith [(dualAdmissibleReal_iff _ _ _).mp (hadm₀ n) x y]
  have hadm₁ : ∀ n, DualAdmissibleReal c (φ₀ n) (ψ₁ n) := fun n ↦ by
    rw [dualAdmissibleReal_iff]
    intro x y
    have h : ψ₁ n y ≤ c (x, y) - φ₀ n x := ciInf_le (bddBelow_cost_sub c (φ₀ n) y) x
    linarith
  have hφ₁_ge : ∀ n x, φ₀ n x ≤ φ₁ n x := fun n x ↦
    le_ciInf fun y ↦ by linarith [(dualAdmissibleReal_iff _ _ _).mp (hadm₁ n) x y]
  have hadm₂ : ∀ n, DualAdmissibleReal c (φ₁ n) (ψ₁ n) := fun n ↦ by
    rw [dualAdmissibleReal_iff]
    intro x y
    have h : φ₁ n x ≤ c (x, y) - ψ₁ n y := ciInf_le (bddBelow_cost_sub_symm c (ψ₁ n) x) y
    linarith
  have hψ₁_eq : ∀ n y, ψ₁ n y = ⨅ x, (c (x, y) - φ₁ n x) := fun n y ↦
    le_antisymm
      (le_ciInf fun x ↦ by linarith [(dualAdmissibleReal_iff _ _ _).mp (hadm₂ n) x y])
      (ciInf_mono (bddBelow_cost_sub c (φ₁ n) y) fun x ↦ sub_le_sub_left (hφ₁_ge n x) _)
  have hφn_eq : ∀ n x, φn n x = ⨅ y, (c (x, y) - ψn n y) := fun n x ↦ by
    have hshift : (fun y ↦ c (x, y) - ψn n y) = fun y ↦ (c (x, y) - ψ₁ n y) - φ₁ n x₀ := by
      ext y; change c (x, y) - (ψ₁ n y + φ₁ n x₀) = _; ring
    change φ₁ n x - φ₁ n x₀ = _
    rw [hshift, ciInf_sub_const' (bddBelow_cost_sub_symm c (ψ₁ n) x)]
    rfl
  have hψn_eq : ∀ n y, ψn n y = ⨅ x, (c (x, y) - φn n x) := fun n y ↦ by
    have hshift : (fun x ↦ c (x, y) - φn n x) = fun x ↦ (c (x, y) - φ₁ n x) + φ₁ n x₀ := by
      ext x; change c (x, y) - (φ₁ n x - φ₁ n x₀) = _; ring
    change ψ₁ n y + φ₁ n x₀ = _
    rw [hshift, ciInf_add_const' (bddBelow_cost_sub c (φ₁ n) y), hψ₁_eq n y]
  have hadm_n : ∀ n, DualAdmissibleReal c (φn n) (ψn n) := fun n ↦ by
    rw [dualAdmissibleReal_iff]
    intro x y
    change (φ₁ n x - φ₁ n x₀) + (ψ₁ n y + φ₁ n x₀) ≤ c (x, y)
    linarith [(dualAdmissibleReal_iff _ _ _).mp (hadm₂ n) x y]
  have hval_n : ∀ n : ℕ,
      dualSupCompact c ε P Q - 1 / ((n : ℝ) + 1) < dualObj ε P Q (φn n) (ψn n) := fun n ↦ by
    have hmono : dualObj ε P Q (φ₀ n) (ψ₀ n) ≤ dualObj ε P Q (φ₁ n) (ψ₁ n) :=
      dualObj_mono hε
        ((φ₀ n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((φ₁ n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_exp_div ε (ψ₀ n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_exp_div ε (ψ₁ n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (hφ₁_ge n) (hψ₁_ge n)
    have hsh : dualObj ε P Q (φn n) (ψn n) = dualObj ε P Q (φ₁ n) (ψ₁ n) := by
      have h1 : (⇑(φn n) : X → ℝ) = fun x ↦ φ₁ n x + (-(φ₁ n x₀)) := by
        ext x; change φ₁ n x - φ₁ n x₀ = _; ring
      have h2 : (⇑(ψn n) : Y → ℝ) = fun y ↦ ψ₁ n y - (-(φ₁ n x₀)) := by
        ext y; change ψ₁ n y + φ₁ n x₀ = _; ring
      rw [h1, h2]
      exact dualObj_add_const_sub_const hε
        ((φ₁ n).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        ((continuous_exp_div ε (ψ₁ n)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (-(φ₁ n x₀))
    linarith [hval₀ n, hmono, hsh]
  -- Equiboundedness
  have hc_abs : ∀ z, |c z| ≤ ‖c‖ := fun z ↦ by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm c z
  have hφn_x0 : ∀ n, φn n x₀ = 0 := fun n ↦ by change φ₁ n x₀ - φ₁ n x₀ = 0; ring
  have hφn_bdd : ∀ n x, |φn n x| ≤ 2 * ‖c‖ := fun n x ↦ by
    rw [← sub_zero (φn n x), ← hφn_x0 n, hφn_eq n x, hφn_eq n x₀]
    refine ciInf_sub_dist_le (bddBelow_cost_sub_symm c (ψn n) x)
      (bddBelow_cost_sub_symm c (ψn n) x₀) fun y ↦ ?_
    have hsub : (c (x, y) - ψn n y) - (c (x₀, y) - ψn n y) = c (x, y) - c (x₀, y) := by ring
    rw [hsub]
    calc |c (x, y) - c (x₀, y)|
        ≤ |c (x, y)| + |c (x₀, y)| := abs_sub _ _
      _ ≤ ‖c‖ + ‖c‖ := add_le_add (hc_abs _) (hc_abs _)
      _ = 2 * ‖c‖ := by ring
  have hψn_bdd : ∀ n y, |ψn n y| ≤ 3 * ‖c‖ := fun n y ↦ by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · rw [hψn_eq n y]
      exact le_ciInf fun x ↦ by
        linarith [(abs_le.mp (hc_abs (x, y))).1, (abs_le.mp (hφn_bdd n x)).2]
    · have hle : ψn n y ≤ c (x₀, y) - φn n x₀ := by
        rw [hψn_eq n y]; exact ciInf_le (bddBelow_cost_sub c (φn n) y) x₀
      rw [hφn_x0 n, sub_zero] at hle
      have h0 : 0 ≤ ‖c‖ := norm_nonneg c
      linarith [(abs_le.mp (hc_abs (x₀, y))).2]
  -- Equicontinuity from uniform continuity of c
  have hc_uc : UniformContinuous c := CompactSpace.uniformContinuous_of_continuous c.continuous
  have hφn_equi : Equicontinuous fun n ↦ ⇑(φn n) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    rw [Metric.uniformContinuous_iff] at hc_uc
    obtain ⟨ρ, hρ, huc⟩ := hc_uc (δ / 2) (half_pos hδ)
    refine ⟨ρ, hρ, fun x' hx' n ↦ ?_⟩
    rw [Real.dist_eq, hφn_eq n x, hφn_eq n x']
    have hle := ciInf_sub_dist_le (bddBelow_cost_sub_symm c (ψn n) x)
      (bddBelow_cost_sub_symm c (ψn n) x') (C := δ / 2) fun y ↦ by
      have hsub : (c (x, y) - ψn n y) - (c (x', y) - ψn n y) = c (x, y) - c (x', y) := by ring
      rw [hsub, ← Real.dist_eq]
      refine (huc (a := (x, y)) (b := (x', y)) ?_).le
      simpa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm] using hx'
    linarith
  have hψn_equi : Equicontinuous fun n ↦ ⇑(ψn n) := by
    intro y
    rw [Metric.equicontinuousAt_iff]
    intro δ hδ
    rw [Metric.uniformContinuous_iff] at hc_uc
    obtain ⟨ρ, hρ, huc⟩ := hc_uc (δ / 2) (half_pos hδ)
    refine ⟨ρ, hρ, fun y' hy' n ↦ ?_⟩
    rw [Real.dist_eq, hψn_eq n y, hψn_eq n y']
    have hle := ciInf_sub_dist_le (bddBelow_cost_sub c (φn n) y)
      (bddBelow_cost_sub c (φn n) y') (C := δ / 2) fun x ↦ by
      have hsub : (c (x, y) - φn n x) - (c (x, y') - φn n x) = c (x, y) - c (x, y') := by ring
      rw [hsub, ← Real.dist_eq]
      refine (huc (a := (x, y)) (b := (x, y')) ?_).le
      simpa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm] using hy'
    linarith
  -- Arzelà-Ascoli compactness and convergent subsequence
  have hKφ : IsCompact (closure (Set.range φn)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hφn_equi fun x ↦
      ⟨Set.Icc (-(2 * ‖c‖)) (2 * ‖c‖), isCompact_Icc, fun n ↦ abs_le.mp (hφn_bdd n x)⟩
  have hKψ : IsCompact (closure (Set.range ψn)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous hψn_equi fun y ↦
      ⟨Set.Icc (-(3 * ‖c‖)) (3 * ‖c‖), isCompact_Icc, fun n ↦ abs_le.mp (hψn_bdd n y)⟩
  have hKprod : IsCompact (closure (Set.range φn) ×ˢ closure (Set.range ψn)) := hKφ.prod hKψ
  obtain ⟨⟨φs, ψs⟩, _, u, hu_mono, hu_tend⟩ :=
    hKprod.tendsto_subseq (x := fun n ↦ (φn n, ψn n)) fun n ↦
      ⟨subset_closure ⟨n, rfl⟩, subset_closure ⟨n, rfl⟩⟩
  have hφ_tend : Tendsto (fun k ↦ φn (u k)) atTop (𝓝 φs) :=
    (continuous_fst.tendsto (φs, ψs)).comp hu_tend
  have hψ_tend : Tendsto (fun k ↦ ψn (u k)) atTop (𝓝 ψs) :=
    (continuous_snd.tendsto (φs, ψs)).comp hu_tend
  have hadm_s : DualAdmissibleReal c φs ψs := by
    rw [dualAdmissibleReal_iff]
    intro x y
    exact le_of_tendsto
      ((tendsto_eval_of_tendsto_continuousMap hφ_tend x).add
        (tendsto_eval_of_tendsto_continuousMap hψ_tend y))
      (Filter.Eventually.of_forall fun k ↦ (dualAdmissibleReal_iff _ _ _).mp (hadm_n (u k)) x y)
  have hobj_tend : Tendsto (fun k ↦ dualObj ε P Q (φn (u k)) (ψn (u k))) atTop
      (𝓝 (dualObj ε P Q φs ψs)) :=
    (continuous_dualObj_compact hε P Q).continuousAt.tendsto.comp hu_tend
  have hobj_eq : dualObj ε P Q φs ψs = dualSupCompact c ε P Q := by
    refine le_antisymm (le_csSup hSbdd ⟨φs, ψs, hadm_s, rfl⟩) ?_
    have hlo : Tendsto (fun k : ℕ ↦ dualSupCompact c ε P Q - 1 / ((u k : ℝ) + 1)) atTop
        (𝓝 (dualSupCompact c ε P Q)) := by
      have hzero : Tendsto (fun k : ℕ ↦ 1 / ((u k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hu_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub hzero
    exact le_of_tendsto_of_tendsto hlo hobj_tend
      (Filter.Eventually.of_forall fun k ↦ (hval_n (u k)).le)
  have hψs_eq : ∀ y, ψs y = ⨅ x, (c (x, y) - φs x) := fun y ↦ by
    have hL : Tendsto (fun k ↦ ⨅ x, (c (x, y) - φn (u k) x)) atTop (𝓝 (ψs y)) := by
      simpa only [← hψn_eq] using tendsto_eval_of_tendsto_continuousMap hψ_tend y
    have hR : Tendsto (fun k ↦ ⨅ x, (c (x, y) - φn (u k) x)) atTop
        (𝓝 (⨅ x, (c (x, y) - φs x))) := by
      rw [Metric.tendsto_atTop] at hφ_tend ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := hφ_tend δ hδ
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      refine (ciInf_sub_dist_le (bddBelow_cost_sub c (φn (u k)) y)
        (bddBelow_cost_sub c φs y) (C := dist (φn (u k)) φs) fun x ↦ ?_).trans_lt (hN k hk)
      have hsub : (c (x, y) - φn (u k) x) - (c (x, y) - φs x) = -(φn (u k) x - φs x) := by ring
      rw [hsub, abs_neg, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist x
    exact tendsto_nhds_unique hL hR
  have hφs_eq : ∀ x, φs x = ⨅ y, (c (x, y) - ψs y) := fun x ↦ by
    have hL : Tendsto (fun k ↦ ⨅ y, (c (x, y) - ψn (u k) y)) atTop (𝓝 (φs x)) := by
      simpa only [← hφn_eq] using tendsto_eval_of_tendsto_continuousMap hφ_tend x
    have hR : Tendsto (fun k ↦ ⨅ y, (c (x, y) - ψn (u k) y)) atTop
        (𝓝 (⨅ y, (c (x, y) - ψs y))) := by
      rw [Metric.tendsto_atTop] at hψ_tend ⊢
      intro δ hδ
      obtain ⟨N, hN⟩ := hψ_tend δ hδ
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      refine (ciInf_sub_dist_le (bddBelow_cost_sub_symm c (ψn (u k)) x)
        (bddBelow_cost_sub_symm c ψs x) (C := dist (ψn (u k)) ψs) fun y ↦ ?_).trans_lt (hN k hk)
      have hsub : (c (x, y) - ψn (u k) y) - (c (x, y) - ψs y) = -(ψn (u k) y - ψs y) := by ring
      rw [hsub, abs_neg, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist y
    exact tendsto_nhds_unique hL hR
  refine ⟨φs, ψs, hadm_s, ⟨⟨φs, ψs, hadm_s, rfl⟩, fun r hr ↦ ?_⟩, hobj_eq, hψs_eq, hφs_eq⟩
  rw [hobj_eq, dualSupCompact_def]
  exact le_csSup hSbdd hr

end CompactAttainment

section DualityFunctional

variable {X Y : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Convexity of `dualityF`** (Lemma C.2, first claim). -/
theorem dualityF_convex (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    ConvexOn ℝ Set.univ (dualityF c ε P Q) := by
  refine ⟨convex_univ, fun p₀ _ p₁ _ a b ha hb hab ↦ ?_⟩
  obtain ⟨φ₀, ψ₀, hadm₀, _, hmax₀, _, _⟩ := exists_dual_maximizer_compact (c - p₀) hε P Q
  obtain ⟨φ₁, ψ₁, hadm₁, _, hmax₁, _, _⟩ := exists_dual_maximizer_compact (c - p₁) hε P Q
  have ha_eq : a = 1 - b := by linarith
  subst ha_eq
  let φt : C(X, ℝ) := (1 - b) • φ₀ + b • φ₁
  let ψt : C(Y, ℝ) := (1 - b) • ψ₀ + b • ψ₁
  have hadm_t : DualAdmissibleReal (c - ((1 - b) • p₀ + b • p₁)) φt ψt := by
    rw [dualAdmissibleReal_iff]
    intro x y
    have h0 := (dualAdmissibleReal_iff _ _ _).mp hadm₀ x y
    have h1 := (dualAdmissibleReal_iff _ _ _).mp hadm₁ x y
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul, φt, ψt] at h0 h1 ⊢
    nlinarith
  have hconc : (1 - b) * dualObj ε P Q φ₀ ψ₀ + b * dualObj ε P Q φ₁ ψ₁ ≤
      dualObj ε P Q φt ψt :=
    dualObj_concave hε
      (φ₀.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (φ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((continuous_exp_div ε ψ₀).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_exp_div ε ψ₁).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      hb (by linarith)
  have hle_sup : dualObj ε P Q φt ψt ≤ dualSupCompact (c - ((1 - b) • p₀ + b • p₁)) ε P Q := by
    obtain ⟨_, hbdd⟩ := dualObj_set_nonempty_bddAbove (c - ((1 - b) • p₀ + b • p₁)) hε P Q
    exact le_csSup hbdd ⟨φt, ψt, hadm_t, rfl⟩
  simp only [dualityF_def, smul_eq_mul]
  nlinarith [hmax₀, hmax₁, hconc, hle_sup]

/-- **Epigraph convexity** of `(dualityF c ε P Q · : EReal)` for Fenchel-Moreau duality. -/
theorem convex_epigraph_dualityF (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    Convex ℝ {q : C(X × Y, ℝ) × ℝ | (dualityF c ε P Q q.1 : EReal) ≤ (q.2 : EReal)} := by
  have hconv := dualityF_convex c hε P Q
  rintro ⟨p₀, r₀⟩ hr₀ ⟨p₁, r₁⟩ hr₁ a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hr₀ hr₁ ⊢
  have h := hconv.2 (Set.mem_univ p₀) (Set.mem_univ p₁) ha hb hab
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h ⊢
  nlinarith

/-- **1-Lipschitz continuity of `dualityF`**: `|F(p₁) - F(p₂)| ≤ ‖p₁ - p₂‖`. -/
theorem dualityF_lipschitz (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (p₁ p₂ : C(X × Y, ℝ)) :
    |dualityF c ε P Q p₁ - dualityF c ε P Q p₂| ≤ ‖p₁ - p₂‖ := by
  have hone : ∀ q₁ q₂ : C(X × Y, ℝ),
      dualityF c ε P Q q₂ - dualityF c ε P Q q₁ ≤ ‖q₁ - q₂‖ := fun q₁ q₂ ↦ by
    obtain ⟨φ₁, ψ₁, hadm₁, _, hmax₁, _, _⟩ := exists_dual_maximizer_compact (c - q₁) hε P Q
    let r := ‖q₁ - q₂‖
    let φ₂ : C(X, ℝ) := φ₁ - ContinuousMap.const X r
    have hadm₂ : DualAdmissibleReal (c - q₂) φ₂ ψ₁ := by
      rw [dualAdmissibleReal_iff]
      intro x y
      have h1 := (dualAdmissibleReal_iff _ _ _).mp hadm₁ x y
      have hdiff : q₂ (x, y) - q₁ (x, y) ≤ r := by
        have h := ContinuousMap.norm_coe_le_norm (q₁ - q₂) (x, y)
        rw [Real.norm_eq_abs, ContinuousMap.sub_apply] at h
        linarith [(abs_le.mp h).1]
      simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply, φ₂] at h1 ⊢
      linarith
    have hobj₂ : dualObj ε P Q φ₂ ψ₁ = dualObj ε P Q φ₁ ψ₁ - r := by
      rw [dualObj_def, dualObj_def]
      have hφ₁_int : Integrable φ₁ P :=
        φ₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsub_int : ∫ x, φ₂ x ∂P = (∫ x, φ₁ x ∂P) - r := by
        change ∫ x, (φ₁ x - r) ∂P = _
        rw [integral_sub hφ₁_int (integrable_const r), integral_const, probReal_univ, one_smul]
      rw [hsub_int]
      ring
    have hle : dualObj ε P Q φ₂ ψ₁ ≤ dualSupCompact (c - q₂) ε P Q := by
      obtain ⟨_, hbdd⟩ := dualObj_set_nonempty_bddAbove (c - q₂) hε P Q
      exact le_csSup hbdd ⟨φ₂, ψ₁, hadm₂, rfl⟩
    rw [dualityF_def, dualityF_def]
    linarith [hmax₁, hobj₂, hle]
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · linarith [hone p₁ p₂]
  · have h := hone p₂ p₁
    rw [norm_sub_rev] at h
    linarith

/-- **Continuity of `dualityF`** on `C(X × Y, ℝ)`. -/
theorem dualityF_continuous (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    Continuous (dualityF c ε P Q) := by
  have hlip : LipschitzWith 1 (dualityF c ε P Q) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro p₁ p₂
    simpa [Real.dist_eq, dist_eq_norm] using dualityF_lipschitz c hε P Q p₁ p₂
  exact hlip.continuous

/-- **Lower semicontinuity of `dualityF`** (Lemma C.2, second claim). -/
theorem dualityF_lowerSemicontinuous (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    LowerSemicontinuous (dualityF c ε P Q) :=
  (dualityF_continuous c hε P Q).lowerSemicontinuous

/-- Canonical duality pairing between `C(K, ℝ)` and `RadonSignedMeasure K` via the signed
Riesz-Markov-Kakutani functional `p ↦ μ.toContinuousMapDual p`. -/
noncomputable def rieszPairing {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] :
    C(K, ℝ) →ₗ[ℝ] RadonSignedMeasure K →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun μ ↦ μ.toContinuousMapDual p
      map_add' := fun μ ν ↦ by rw [map_add]; rfl
      map_smul' := fun r μ ↦ by rw [map_smul]; rfl }
  map_add' p q := by ext μ; exact map_add μ.toContinuousMapDual p q
  map_smul' r p := by ext μ; exact map_smul μ.toContinuousMapDual r p

@[simp]
theorem rieszPairing_apply {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] (p : C(K, ℝ)) (μ : RadonSignedMeasure K) :
    rieszPairing p μ = μ.toContinuousMapDual p := by
  rfl

/-- **Fenchel-Moreau biconjugate identity** `F** = F` (Lemma C.2, final claim). -/
theorem dualityF_biconjugate (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    TauCeti.fenchelConjugate rieszPairing.flip
      (TauCeti.fenchelConjugate rieszPairing (fun p ↦ (dualityF c ε P Q p : EReal))) =
      fun p ↦ (dualityF c ε P Q p : EReal) := by
  refine TauCeti.fenchelConjugate_flip_fenchelConjugate_eq ?_ ?_ ?_ (fun _ ↦ EReal.coe_ne_bot _)
  · intro ℓ
    obtain ⟨μ, hμ⟩ := RadonSignedMeasure.toContinuousMapDual_surjective (K := X × Y) ℓ
    exact ⟨μ, fun p ↦ by rw [rieszPairing_apply, hμ]⟩
  · exact convex_epigraph_dualityF c hε P Q
  · exact (continuous_coe_real_ereal.comp (dualityF_continuous c hε P Q)).lowerSemicontinuous

end DualityFunctional

section CompactStrongDuality

variable {X Y : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private theorem measure_eq_of_forall_integral_continuous_eq
    {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ ν : Measure K} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(K, ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) : μ = ν := by
  have hdual : (RadonSignedMeasure.ofMeasure μ).toContinuousMapDual =
      (RadonSignedMeasure.ofMeasure ν).toContinuousMapDual := by
    ext f
    rw [RadonSignedMeasure.toContinuousMapDual_ofMeasure,
      RadonSignedMeasure.toContinuousMapDual_ofMeasure]
    exact h f
  have hradon : RadonSignedMeasure.ofMeasure μ = RadonSignedMeasure.ofMeasure ν :=
    RadonSignedMeasure.toContinuousMapDual.injective hdual
  ext s hs
  have hreal : μ.real s = ν.real s := by
    have := congrArg (fun τ : RadonSignedMeasure K ↦ τ s) hradon
    simpa [RadonSignedMeasure.ofMeasure_apply hs] using this
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ s),
    ← ENNReal.ofReal_toReal (measure_ne_top ν s)]
  exact congrArg ENNReal.ofReal hreal

omit [MetricSpace X] [CompactSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [BorelSpace Y] in
private theorem isProbabilityMeasure_of_fst_eq {μ : Measure (X × Y)}
    {P : Measure X} [IsProbabilityMeasure P] (hfst : μ.fst = P) :
    IsProbabilityMeasure μ := by
  constructor
  have h := congrArg (fun ν : Measure X ↦ ν Set.univ) hfst
  rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ, measure_univ (μ := P)] at h
  exact h

private theorem iSup_nat_linear_eq_top (a b : ℝ) (hb : 0 < b) :
    (⨆ n : ℕ, ((a + (n : ℝ) * b : ℝ) : EReal)) = ⊤ := by
  rw [iSup_eq_top]
  intro y hy
  induction y using EReal.rec with
  | bot => exact ⟨0, EReal.bot_lt_coe _⟩
  | coe r =>
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - a) / b)
    refine ⟨n, EReal.coe_lt_coe_iff.mpr ?_⟩
    have := (div_lt_iff₀ hb).mp hn
    linarith
  | top => exact absurd rfl hy.ne

private theorem coe_ennreal_iSup' {ι : Sort*} [Nonempty ι] (f : ι → ℝ≥0∞) :
    ((⨆ i, f i : ℝ≥0∞) : EReal) = ⨆ i, ((f i : ℝ≥0∞) : EReal) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ EReal.coe_ennreal_le_coe_ennreal_iff.mpr (le_iSup f i))
  set b := ⨆ i, ((f i : ℝ≥0∞) : EReal)
  have hb0 : 0 ≤ b := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (EReal.coe_ennreal_nonneg (f i₀)).trans (le_iSup (fun i ↦ ((f i : ℝ≥0∞) : EReal)) i₀)
  rw [← EReal.coe_toENNReal hb0, EReal.coe_ennreal_le_coe_ennreal_iff]
  refine iSup_le fun i ↦ ?_
  have hi : ((f i : ℝ≥0∞) : EReal) ≤ (b.toENNReal : EReal) := by
    rw [EReal.coe_toENNReal hb0]
    exact le_iSup (fun j ↦ ((f j : ℝ≥0∞) : EReal)) i
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hi

private theorem dualityF_conjugate_eq_iSup_triple (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (π : RadonSignedMeasure (X × Y)) :
    TauCeti.fenchelConjugate rieszPairing (fun p ↦ (dualityF c ε P Q p : EReal)) π =
      ⨆ (p : C(X × Y, ℝ)) (φ : C(X, ℝ)) (ψ : C(Y, ℝ)) (_ : DualAdmissibleReal (c - p) φ ψ),
        ((π.toContinuousMapDual p + dualObj ε P Q φ ψ : ℝ) : EReal) := by
  rw [TauCeti.fenchelConjugate_apply]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun p ↦ ?_
    obtain ⟨φ, ψ, hadm, _, hmax, _, _⟩ := exists_dual_maximizer_compact (c - p) hε P Q
    rw [rieszPairing_apply, dualityF_def, ← EReal.coe_sub, sub_neg_eq_add, ← hmax]
    exact le_iSup_of_le p (le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hadm le_rfl)))
  · refine iSup_le fun p ↦ iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ ?_
    refine le_trans ?_ (le_iSup _ p)
    rw [rieszPairing_apply, dualityF_def, ← EReal.coe_sub, sub_neg_eq_add]
    obtain ⟨_, hbdd⟩ := dualObj_set_nonempty_bddAbove (c - p) hε P Q
    have hle : dualObj ε P Q φ ψ ≤ dualSupCompact (c - p) ε P Q :=
      le_csSup hbdd ⟨φ, ψ, hadm, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private theorem iSup_continuousMap_dv_eq_klDiv
    (R Q : Measure Y) [IsProbabilityMeasure R] [IsProbabilityMeasure Q] :
    (⨆ g : C(Y, ℝ),
        ((∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q) : ℝ) : EReal)) =
      ((klDiv R Q : ℝ≥0∞) : EReal) := by
  have : (R + Q).WeaklyRegular := by
    have : (R + Q).Regular := inferInstance
    infer_instance
  have hdv := TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp
    (μ := R) (ν := Q)
  refine le_antisymm ?_ ?_
  · refine iSup_le fun g ↦ ?_
    let gb : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact g
    have hle : ENNReal.ofReal (∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q)) ≤ klDiv R Q := by
      rw [hdv]
      exact le_iSup (fun f : Y →ᵇ ℝ ↦
        ENNReal.ofReal (∫ y, f y ∂R - Real.log (∫ y, Real.exp (f y) ∂Q))) gb
    calc ((∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q) : ℝ) : EReal)
        ≤ ((ENNReal.ofReal (∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q)) : ℝ≥0∞) : EReal) := by
          rw [EReal.coe_ennreal_ofReal]
          exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)
      _ ≤ ((klDiv R Q : ℝ≥0∞) : EReal) := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle
  · rw [hdv, coe_ennreal_iSup']
    refine iSup_le fun f ↦ ?_
    set v := ∫ y, f y ∂R - Real.log (∫ y, Real.exp (f y) ∂Q)
    rw [EReal.coe_ennreal_ofReal]
    rcases le_total 0 v with hv | hv
    · rw [max_eq_left hv]
      exact le_iSup (fun g : C(Y, ℝ) ↦
        ((∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q) : ℝ) : EReal)) f.toContinuousMap
    · rw [max_eq_right hv]
      have h0 : ((∫ y, (0 : C(Y, ℝ)) y ∂R - Real.log (∫ y, Real.exp ((0 : C(Y, ℝ)) y) ∂Q) : ℝ) :
          EReal) = 0 := by
        simp [integral_const, probReal_univ]
      rw [EReal.coe_zero, ← h0]
      exact le_iSup (fun g : C(Y, ℝ) ↦
        ((∫ y, g y ∂R - Real.log (∫ y, Real.exp (g y) ∂Q) : ℝ) : EReal)) 0

/-- **Proposition C.3 (`prop:LTcomputation`), first part**: explicit formula for the Fenchel
conjugate `F*(π)` on `RadonSignedMeasure (X × Y)`. -/
theorem dualityF_conjugate_eq (c : C(X × Y, ℝ)) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (π : RadonSignedMeasure (X × Y))
    [Decidable (0 ≤ π ∧ π.toSignedMeasure.toJordanDecomposition.posPart.fst = P)] :
    TauCeti.fenchelConjugate rieszPairing (fun p ↦ (dualityF c ε P Q p : EReal)) π =
      if 0 ≤ π ∧ π.toSignedMeasure.toJordanDecomposition.posPart.fst = P then
        ((∫ z, c z ∂π.toSignedMeasure.toJordanDecomposition.posPart : ℝ) : EReal) +
          (((ε : ℝ≥0∞) *
            klDiv π.toSignedMeasure.toJordanDecomposition.posPart.snd Q : ℝ≥0∞) : EReal)
      else ⊤ := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  rw [dualityF_conjugate_eq_iSup_triple c hε P Q π]
  set μ := π.toSignedMeasure.toJordanDecomposition.posPart
  by_cases hπ : 0 ≤ π
  · -- π is a nonnegative measure, represented by μ
    have hneg : π.toSignedMeasure.toJordanDecomposition.negPart = 0 :=
      RadonSignedMeasure.negPart_eq_zero_of_nonneg hπ
    have hdual_eq : ∀ p : C(X × Y, ℝ), π.toContinuousMapDual p = ∫ z, p z ∂μ := fun p ↦ by
      rw [RadonSignedMeasure.toContinuousMapDual_apply, hneg, integral_zero_measure, sub_zero]
    have hcollapse :
        (⨆ (p : C(X × Y, ℝ)) (φ : C(X, ℝ)) (ψ : C(Y, ℝ)) (_ : DualAdmissibleReal (c - p) φ ψ),
          ((π.toContinuousMapDual p + dualObj ε P Q φ ψ : ℝ) : EReal)) =
        ⨆ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
          (((∫ z, c z ∂μ) + ((∫ x, φ x ∂P) - ∫ x, φ x ∂μ.fst) +
            (ε : ℝ) * ((∫ y, -(ψ y) / (ε : ℝ) ∂μ.snd) -
              Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) : ℝ) : EReal) := by
      have hc_int : Integrable c μ :=
        c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hrewrite : ∀ (φ : C(X, ℝ)) (ψ : C(Y, ℝ)),
          (∫ z, (c z - φ z.1 - ψ z.2) ∂μ) + dualObj ε P Q φ ψ =
            (∫ z, c z ∂μ) + ((∫ x, φ x ∂P) - ∫ x, φ x ∂μ.fst) +
              (ε : ℝ) * ((∫ y, -(ψ y) / (ε : ℝ) ∂μ.snd) -
                Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) := fun φ ψ ↦ by
        have hφ_int : Integrable (fun z : X × Y ↦ φ z.1) μ :=
          (φ.continuous.comp continuous_fst).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hψ_int : Integrable (fun z : X × Y ↦ ψ z.2) μ :=
          (ψ.continuous.comp continuous_snd).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hfst_int : ∫ z : X × Y, φ z.1 ∂μ = ∫ x, φ x ∂μ.fst :=
          (integral_map measurable_fst.aemeasurable φ.continuous.aestronglyMeasurable).symm
        have hsnd_int : ∫ z : X × Y, ψ z.2 ∂μ = ∫ y, ψ y ∂μ.snd :=
          (integral_map measurable_snd.aemeasurable ψ.continuous.aestronglyMeasurable).symm
        have hsub1 : ∫ z, (c z - φ z.1 - ψ z.2) ∂μ =
            (∫ z, (c z - φ z.1) ∂μ) - ∫ z, ψ z.2 ∂μ := integral_sub (hc_int.sub hφ_int) hψ_int
        have hsub2 : ∫ z, (c z - φ z.1) ∂μ = (∫ z, c z ∂μ) - ∫ z, φ z.1 ∂μ :=
          integral_sub hc_int hφ_int
        rw [hsub1, hsub2, hfst_int, hsnd_int, dualObj_def, integral_div, integral_neg]
        field_simp [hεr.ne']
        ring
      refine le_antisymm ?_ ?_
      · refine iSup_le fun p ↦ iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hadm ↦ ?_
        refine le_trans ?_ (le_iSup_of_le φ (le_iSup_of_le ψ le_rfl))
        rw [← hrewrite φ ψ, hdual_eq p]
        have hp_int : Integrable p μ :=
          p.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hq_int : Integrable (fun z : X × Y ↦ c z - φ z.1 - ψ z.2) μ :=
          ((c.continuous.sub (φ.continuous.comp continuous_fst)).sub
            (ψ.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint : ∫ z, p z ∂μ ≤ ∫ z, (c z - φ z.1 - ψ z.2) ∂μ :=
          integral_mono hp_int hq_int fun z ↦ by
            have h := (dualAdmissibleReal_iff _ _ _).mp hadm z.1 z.2
            simp only [ContinuousMap.sub_apply] at h
            linarith
        exact EReal.coe_le_coe_iff.mpr (by linarith)
      · refine iSup_le fun φ ↦ iSup_le fun ψ ↦ ?_
        let p₀ : C(X × Y, ℝ) :=
          ⟨fun z ↦ c z - φ z.1 - ψ z.2,
            (c.continuous.sub (φ.continuous.comp continuous_fst)).sub
              (ψ.continuous.comp continuous_snd)⟩
        have hadm₀ : DualAdmissibleReal (c - p₀) φ ψ := by
          rw [dualAdmissibleReal_iff]
          intro x y
          simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, p₀]
          linarith
        refine le_trans ?_
          (le_iSup_of_le p₀ (le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hadm₀ le_rfl))))
        rw [hdual_eq p₀, ← hrewrite φ ψ]
        rfl
    rw [hcollapse]
    by_cases hfst : μ.fst = P
    · -- Marginal matches P: μ and μ.snd are probability measures
      split_ifs with hcond
      swap
      · exact absurd ⟨hπ, hfst⟩ hcond
      simp only [hfst, sub_self, add_zero]
      have : IsProbabilityMeasure μ := isProbabilityMeasure_of_fst_eq hfst
      have : IsProbabilityMeasure μ.snd :=
        ⟨by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      have hsimp :
          (⨆ (_ : C(X, ℝ)) (ψ : C(Y, ℝ)),
            (((∫ z, c z ∂μ) + (ε : ℝ) * ((∫ y, -(ψ y) / (ε : ℝ) ∂μ.snd) -
              Real.log (∫ y, Real.exp (-(ψ y) / (ε : ℝ)) ∂Q)) : ℝ) : EReal)) =
          ⨆ g : C(Y, ℝ),
            (((∫ z, c z ∂μ) + (ε : ℝ) * ((∫ y, g y ∂μ.snd) -
              Real.log (∫ y, Real.exp (g y) ∂Q)) : ℝ) : EReal) := by
        refine le_antisymm ?_ ?_
        · refine iSup_le fun _ ↦ iSup_le fun ψ ↦ ?_
          let g : C(Y, ℝ) := ⟨fun y ↦ -(ψ y) / (ε : ℝ),
            (continuous_neg.comp ψ.continuous).div_const (ε : ℝ)⟩
          exact le_iSup (fun g : C(Y, ℝ) ↦
            (((∫ z, c z ∂μ) + (ε : ℝ) * ((∫ y, g y ∂μ.snd) -
              Real.log (∫ y, Real.exp (g y) ∂Q)) : ℝ) : EReal)) g
        · refine iSup_le fun g ↦ ?_
          let ψ : C(Y, ℝ) := (-(ε : ℝ)) • g
          have hψg : ∀ y, -(ψ y) / (ε : ℝ) = g y := fun y ↦ by
            simp only [ContinuousMap.smul_apply, smul_eq_mul, ψ]
            field_simp [hεr.ne']
          refine le_trans ?_ (le_iSup_of_le (0 : C(X, ℝ)) (le_iSup_of_le ψ le_rfl))
          simp_rw [hψg]
          exact le_rfl
      rw [hsimp]
      have hdv := iSup_continuousMap_dv_eq_klDiv μ.snd Q
      have hε_ne : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
      have hε_coe : ((ε : ℝ≥0∞) : EReal) = ((ε : ℝ) : EReal) :=
        (EReal.coe_ennreal_toReal ENNReal.coe_ne_top).symm.trans (by simp)
      refine le_antisymm ?_ ?_
      · refine iSup_le fun g ↦ ?_
        rw [EReal.coe_add]
        refine add_le_add_right ?_ _
        rcases eq_or_ne (klDiv μ.snd Q) ∞ with htop | hfin
        · rw [htop, ENNReal.mul_top hε_ne, EReal.coe_ennreal_top]
          exact le_top
        · have hle_kl : ((∫ y, g y ∂μ.snd - Real.log (∫ y, Real.exp (g y) ∂Q) : ℝ) : EReal) ≤
              ((klDiv μ.snd Q : ℝ≥0∞) : EReal) := by
            rw [← hdv]
            exact le_iSup (fun f : C(Y, ℝ) ↦
              ((∫ y, f y ∂μ.snd - Real.log (∫ y, Real.exp (f y) ∂Q) : ℝ) : EReal)) g
          have hkl_coe : ((klDiv μ.snd Q : ℝ≥0∞) : EReal) = ((klDiv μ.snd Q).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hfin).symm
          rw [hkl_coe, EReal.coe_le_coe_iff] at hle_kl
          rw [EReal.coe_ennreal_mul, hε_coe, hkl_coe, ← EReal.coe_mul, EReal.coe_le_coe_iff]
          exact mul_le_mul_of_nonneg_left hle_kl (NNReal.coe_nonneg ε)
      · rcases eq_or_ne (klDiv μ.snd Q) ∞ with htop | hfin
        · rw [htop, ENNReal.mul_top hε_ne, EReal.coe_ennreal_top, EReal.coe_add_top, top_le_iff]
          rw [htop, EReal.coe_ennreal_top] at hdv
          rw [iSup_eq_top] at hdv ⊢
          intro y hy
          induction y using EReal.rec with
          | bot => exact ⟨0, EReal.bot_lt_coe _⟩
          | coe r =>
            obtain ⟨g, hg⟩ := hdv (((r - ∫ z, c z ∂μ) / (ε : ℝ) : ℝ) : EReal) (EReal.coe_lt_top _)
            refine ⟨g, EReal.coe_lt_coe_iff.mpr ?_⟩
            have := (div_lt_iff₀ hεr).mp (EReal.coe_lt_coe_iff.mp hg)
            linarith
          | top => exact absurd rfl hy.ne
        · have hkl_coe : ((klDiv μ.snd Q : ℝ≥0∞) : EReal) = ((klDiv μ.snd Q).toReal : EReal) :=
            (EReal.coe_ennreal_toReal hfin).symm
          have hmul_coe : (((ε : ℝ≥0∞) * klDiv μ.snd Q : ℝ≥0∞) : EReal) =
              (((ε : ℝ) * (klDiv μ.snd Q).toReal : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_mul, hkl_coe, hε_coe, ← EReal.coe_mul]
          rw [hmul_coe, ← EReal.coe_add]
          refine le_of_forall_lt fun y hy ↦ ?_
          induction y using EReal.rec with
          | bot =>
            exact lt_of_lt_of_le (EReal.bot_lt_coe _)
              (le_iSup (fun g : C(Y, ℝ) ↦
                (((∫ z, c z ∂μ) + (ε : ℝ) * ((∫ y, g y ∂μ.snd) -
                  Real.log (∫ y, Real.exp (g y) ∂Q)) : ℝ) : EReal)) (0 : C(Y, ℝ)))
          | top => exact absurd hy not_top_lt
          | coe r =>
            have hr : r < (∫ z, c z ∂μ) + (ε : ℝ) * (klDiv μ.snd Q).toReal :=
              EReal.coe_lt_coe_iff.mp hy
            have hr' : (((r - ∫ z, c z ∂μ) / (ε : ℝ) : ℝ) : EReal) <
                ((klDiv μ.snd Q : ℝ≥0∞) : EReal) := by
              rw [hkl_coe, EReal.coe_lt_coe_iff, div_lt_iff₀ hεr]; linarith
            rw [← hdv] at hr'
            obtain ⟨g, hg⟩ := lt_iSup_iff.mp hr'
            refine lt_of_lt_of_le ?_ (le_iSup (fun f : C(Y, ℝ) ↦
              (((∫ z, c z ∂μ) + (ε : ℝ) * ((∫ y, f y ∂μ.snd) -
                Real.log (∫ y, Real.exp (f y) ∂Q)) : ℝ) : EReal)) g)
            refine EReal.coe_lt_coe_iff.mpr ?_
            have := (div_lt_iff₀ hεr).mp (EReal.coe_lt_coe_iff.mp hg)
            linarith
    · -- Marginal μ.fst ≠ P: unbounded above via test functions φ
      split_ifs with hcond
      · exact absurd hcond.2 hfst
      have hne_int : ∃ φ₀ : C(X, ℝ), ∫ x, φ₀ x ∂P ≠ ∫ x, φ₀ x ∂μ.fst := by
        by_contra h
        push Not at h
        exact hfst (measure_eq_of_forall_integral_continuous_eq fun φ ↦ (h φ).symm)
      obtain ⟨φ₀, hφ₀⟩ := hne_int
      have hpos_ex : ∃ φ₁ : C(X, ℝ), 0 < (∫ x, φ₁ x ∂P) - ∫ x, φ₁ x ∂μ.fst := by
        rcases lt_or_gt_of_ne hφ₀ with hlt | hgt
        · refine ⟨-φ₀, ?_⟩
          have hP : ∫ x, (-φ₀) x ∂P = -(∫ x, φ₀ x ∂P) := integral_neg _
          have hM : ∫ x, (-φ₀) x ∂μ.fst = -(∫ x, φ₀ x ∂μ.fst) := integral_neg _
          linarith
        · exact ⟨φ₀, by linarith⟩
      obtain ⟨φ₁, hφ₁⟩ := hpos_ex
      rw [eq_top_iff, ← iSup_nat_linear_eq_top (∫ z, c z ∂μ) _ hφ₁]
      refine iSup_le fun n ↦ ?_
      refine le_trans ?_ (le_iSup_of_le ((n : ℝ) • φ₁) (le_iSup_of_le (0 : C(Y, ℝ)) le_rfl))
      have hP : ∫ x, ((n : ℝ) • φ₁) x ∂P = (n : ℝ) * ∫ x, φ₁ x ∂P := integral_const_mul _ _
      have hM : ∫ x, ((n : ℝ) • φ₁) x ∂μ.fst = (n : ℝ) * ∫ x, φ₁ x ∂μ.fst :=
        integral_const_mul _ _
      have hψ0 : (∫ y, -((0 : C(Y, ℝ)) y) / (ε : ℝ) ∂μ.snd) -
          Real.log (∫ y, Real.exp (-((0 : C(Y, ℝ)) y) / (ε : ℝ)) ∂Q) = 0 := by
        simp [integral_const, probReal_univ]
      rw [hP, hM, hψ0, mul_zero, add_zero]
      exact EReal.coe_le_coe_iff.mpr (le_of_eq (by ring))
  · -- π is not nonnegative: unbounded above via p = c + n • q with q ≤ 0, ⟨q, π⟩ > 0
    split_ifs with hcond
    · exact absurd hcond.1 hπ
    rw [signedRieszMarkovEquiv_symm_nonneg_iff] at hπ
    push Not at hπ
    obtain ⟨g, hg0, hg_neg⟩ := hπ
    rw [signedRieszMarkovEquiv_symm_apply] at hg_neg
    let q : C(X × Y, ℝ) := -g
    have hq_nonpos : ∀ z, q z ≤ 0 := fun z ↦ neg_nonpos.mpr (hg0 z)
    have hq_pos : 0 < π.toContinuousMapDual q := by
      have : π.toContinuousMapDual q = -(π.toContinuousMapDual g) := map_neg _ g
      linarith
    rw [eq_top_iff, ← iSup_nat_linear_eq_top (π.toContinuousMapDual c) _ hq_pos]
    refine iSup_le fun n ↦ ?_
    let pn : C(X × Y, ℝ) := c + (n : ℝ) • q
    have hadm_n : DualAdmissibleReal (c - pn) (0 : C(X, ℝ)) (0 : C(Y, ℝ)) := by
      rw [dualAdmissibleReal_iff]
      intro x y
      simp only [ContinuousMap.zero_apply, add_zero, ContinuousMap.sub_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, pn]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hqn := hq_nonpos (x, y)
      nlinarith
    refine le_trans ?_
      (le_iSup_of_le pn (le_iSup_of_le (0 : C(X, ℝ))
        (le_iSup_of_le (0 : C(Y, ℝ)) (le_iSup_of_le hadm_n le_rfl))))
    have h0 : dualObj ε P Q (0 : C(X, ℝ)) (0 : C(Y, ℝ)) = 0 := by
      rw [dualObj_def]
      simp [integral_const, probReal_univ]
    have hlin : π.toContinuousMapDual pn =
        π.toContinuousMapDual c + (n : ℝ) * π.toContinuousMapDual q := by
      simp only [pn, map_add, map_smul, smul_eq_mul]
    rw [h0, add_zero, hlin]

/-- **Proposition C.3 (`prop:LTcomputation`), second part**:
`F**(0) = -proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q` for continuous nonnegative cost `c`. -/
theorem dualityF_biconjugate_zero_eq_neg_proxKLDiv
    (c : C(X × Y, ℝ)) (hc : ∀ z, 0 ≤ c z) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    TauCeti.fenchelConjugate rieszPairing.flip
      (TauCeti.fenchelConjugate rieszPairing (fun p ↦ (dualityF c ε P Q p : EReal))) 0 =
      -((proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q : ℝ≥0∞) : EReal) := by
  classical
  let Fstar := TauCeti.fenchelConjugate rieszPairing (fun p ↦ (dualityF c ε P Q p : EReal))
  have h0 : TauCeti.fenchelConjugate rieszPairing.flip Fstar 0 = ⨆ π, -(Fstar π) := by
    rw [TauCeti.fenchelConjugate_apply]
    exact iSup_congr fun π ↦ by simp [LinearMap.flip_apply]
  rw [h0]
  have hneg : (⨆ π, -(Fstar π)) = -(⨅ π, Fstar π) := by
    refine le_antisymm (iSup_le fun π ↦ EReal.neg_le_neg_iff.mpr (iInf_le Fstar π)) ?_
    rw [← EReal.neg_le_neg_iff, neg_neg]
    exact le_iInf fun π ↦ by
      rw [← EReal.neg_le_neg_iff, neg_neg]
      exact le_iSup (fun π ↦ -(Fstar π)) π
  rw [hneg]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [proxKLDiv_def, proxCostOTDiv_def, proxOTDiv_def, EReal.coe_ennreal_iInf]
    refine le_iInf fun R ↦ ?_
    rw [TauCeti.transportCost_def]
    have hadd_iInf :
        ((⨅ μ, ⨅ (_ : TauCeti.IsCoupling μ P (R : Measure Y)),
            ∫⁻ z, ENNReal.ofReal (c z) ∂μ) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q) =
          ⨅ μ, ⨅ (_ : TauCeti.IsCoupling μ P (R : Measure Y)),
            ((∫⁻ z, ENNReal.ofReal (c z) ∂μ) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q) := by
      simp only [ENNReal.iInf_add]
    rw [hadd_iInf, EReal.coe_ennreal_iInf]
    refine le_iInf fun μ ↦ ?_
    rw [EReal.coe_ennreal_iInf]
    refine le_iInf fun hμ ↦ ?_
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    let π := RadonSignedMeasure.ofMeasure μ
    have hπ_nonneg : 0 ≤ π := RadonSignedMeasure.ofMeasure_nonneg μ
    have hjd : π.toSignedMeasure.toJordanDecomposition =
        ⟨μ, 0, Measure.MutuallySingular.zero_right⟩ :=
      SignedMeasure.toJordanDecomposition_eq (by simp [JordanDecomposition.toSignedMeasure, π,
        RadonSignedMeasure.ofMeasure_def, RadonSignedMeasure.toSignedMeasure_ofSignedMeasure])
    have hpos : π.toSignedMeasure.toJordanDecomposition.posPart = μ := by rw [hjd]
    refine le_trans (iInf_le Fstar π) ?_
    dsimp [Fstar]
    rw [dualityF_conjugate_eq c hε P Q π]
    split_ifs with hcond
    swap
    · exact absurd ⟨hπ_nonneg, by rw [hpos, hμ.fst_eq]⟩ hcond
    rw [hpos, hμ.snd_eq]
    have hc_int : Integrable c μ :=
      c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hlint : ∫⁻ z, ENNReal.ofReal (c z) ∂μ = ENNReal.ofReal (∫ z, c z ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hc_int (Filter.Eventually.of_forall hc)).symm
    rw [EReal.coe_ennreal_add, hlint, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hc)]
  · refine le_iInf fun π ↦ ?_
    dsimp [Fstar]
    rw [dualityF_conjugate_eq c hε P Q π]
    split_ifs with h
    · obtain ⟨_, hfst⟩ := h
      set μ := π.toSignedMeasure.toJordanDecomposition.posPart
      have : IsProbabilityMeasure μ := isProbabilityMeasure_of_fst_eq hfst
      have : IsProbabilityMeasure μ.snd :=
        ⟨by rw [Measure.snd_apply MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
      let R : ProbabilityMeasure Y := ⟨μ.snd, inferInstance⟩
      have hμ_coup : TauCeti.IsCoupling μ P (R : Measure Y) := ⟨hfst, rfl⟩
      have hc_int : Integrable c μ :=
        c.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hlint : ∫⁻ z, ENNReal.ofReal (c z) ∂μ = ENNReal.ofReal (∫ z, c z ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hc_int (Filter.Eventually.of_forall hc)).symm
      have htc : TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P (R : Measure Y) ≤
          ENNReal.ofReal (∫ z, c z ∂μ) := by
        rw [← hlint]
        exact TauCeti.transportCost_le_lintegral hμ_coup _
      have hprox : proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q ≤
          ENNReal.ofReal (∫ z, c z ∂μ) + (ε : ℝ≥0∞) * klDiv (R : Measure Y) Q := by
        rw [proxKLDiv_def, proxCostOTDiv_def]
        exact (proxOTDiv_le R).trans (add_le_add_left htc _)
      calc ((proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q : ℝ≥0∞) : EReal)
          ≤ ((ENNReal.ofReal (∫ z, c z ∂μ) + (ε : ℝ≥0∞) * klDiv μ.snd Q : ℝ≥0∞) : EReal) :=
            EReal.coe_ennreal_le_coe_ennreal_iff.mpr hprox
        _ = ((∫ z, c z ∂μ : ℝ) : EReal) + (((ε : ℝ≥0∞) * klDiv μ.snd Q : ℝ≥0∞) : EReal) := by
            rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg hc)]
    · exact le_top

/-- **Compact strong duality (continuous potentials)**: on compact metric Borel spaces `X, Y` with
continuous nonnegative cost `c : C(X × Y, ℝ)` and `ε > 0`,
`proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q = ENNReal.ofReal (dualSupCompact c ε P Q)`. -/
theorem proxKLDiv_eq_dualSupCompact
    (c : C(X × Y, ℝ)) (hc : ∀ z, 0 ≤ c z) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q =
      ENNReal.ofReal (dualSupCompact c ε P Q) := by
  have hbiconj := congrFun (dualityF_biconjugate c hε P Q) 0
  rw [dualityF_biconjugate_zero_eq_neg_proxKLDiv c hc hε P Q, dualityF_def, sub_zero] at hbiconj
  have hneg : ((proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q : ℝ≥0∞) : EReal) =
      ((dualSupCompact c ε P Q : ℝ) : EReal) := by
    have := congrArg Neg.neg hbiconj
    simpa [EReal.coe_neg] using this
  have hsup_nonneg : 0 ≤ dualSupCompact c ε P Q := by
    obtain ⟨_, hbdd⟩ := dualObj_set_nonempty_bddAbove c hε P Q
    have h0 : dualObj ε P Q (0 : C(X, ℝ)) (0 : C(Y, ℝ)) = 0 := by
      rw [dualObj_def]
      simp [integral_const, probReal_univ]
    rw [← h0]
    refine le_csSup hbdd ⟨0, 0, ?_, rfl⟩
    rw [dualAdmissibleReal_iff]
    intro x y
    simpa using hc (x, y)
  rw [← max_eq_left hsup_nonneg, ← EReal.coe_ennreal_ofReal] at hneg
  exact EReal.coe_ennreal_injective hneg

/-- **Compact strong duality (bounded continuous potentials)**: on compact metric Borel spaces
`X, Y` with continuous nonnegative cost `c : C(X × Y, ℝ)` and `ε > 0`, `proxKLDiv` equals
`dualSupBounded`. -/
theorem proxKLDiv_eq_dualSupBounded_compact
    (c : C(X × Y, ℝ)) (hc : ∀ z, 0 ≤ c z) {ε : ℝ≥0} (hε : 0 < ε)
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q =
      dualSupBounded (fun z ↦ ENNReal.ofReal (c z)) ε P Q := by
  refine le_antisymm ?_ (dualSupBounded_le_proxKLDiv _ hε P Q)
  rw [proxKLDiv_eq_dualSupCompact c hc hε P Q]
  obtain ⟨φ, ψ, hadm, _, hmax, _, _⟩ := exists_dual_maximizer_compact c hε P Q
  rw [← hmax, dualSupBounded_def]
  let φb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact φ
  let ψb : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ψ
  have hadm_b : DualAdmissible (fun z ↦ ENNReal.ofReal (c z)) φb ψb :=
    (dualAdmissible_ofReal_iff hc φb ψb).2 hadm
  exact le_iSup_of_le φb (le_iSup_of_le ψb (le_iSup_of_le hadm_b le_rfl))

end CompactStrongDuality

end Papers.arxiv_2505_12097
