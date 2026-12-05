module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Solal Martin, Emilie Chouzenoux,
Víctor Elvira, "A novel sequential method for building upper and lower bounds of moments
of distributions", arXiv:2512.01761 (v2), https://arxiv.org/abs/2512.01761. Original paper
copyright (c) 2025-2026 Solal Martin, Emilie Chouzenoux, Víctor Elvira, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_01761.Convergence

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Sharpness Counterexample for Sequential Moment Convergence

Formalization of the sharpness counterexample for Section 4.2
(`04_convergence_proofs.tex`, lines 1–2 and 497–501) of Solal Martin, Emilie Chouzenoux,
and Víctor Elvira, *A novel sequential method for building upper and lower bounds of moments
of distributions* (`arXiv:2512.01761v2`), under standard Lean axioms.

In `arXiv:2512.01761v2`, `04_convergence_proofs.tex:1–2` explicitly assumes continuous `β, ν`
alongside Assumptions `\ref{assump1}` and `\ref{assump2}`, and `04_convergence_proofs.tex:497–501`
uses continuity and strict positivity of `β` and `ν` on a compact set `K` to obtain uniform
bounds on the component standard deviations. We establish a necessity counterexample showing that
this compact boundedness / continuity safeguard on `β` cannot be omitted: on the standard Gaussian
potential `quadPotential` (`φ(x) = x^2 / 2`) with constant minorant curvature `ν = 1` and the
constructive dense monotone tangency sequence `dyadicTangencySeq 0`, the majorant curvature
`unboundedDyadicBeta` satisfies `HasMajorantCurvature quadPotential unboundedDyadicBeta`
(Assumption 1 without compact boundedness / continuity), yet for **every** monomial degree `k : ℕ`
and **every** iteration `n : ℕ`,
`1 / 2 * Real.exp (-2) * (1 - Real.exp (-1)) ≤ compoundGap (monomialFun k) ...`, so `compoundGap`
does **not** converge to `0`. Dropping the local compact boundedness / continuity hypothesis on `β`
from `04_convergence_proofs.tex:1–2, 497–501` therefore breaks convergence
(`Convergence.tendsto_compoundGap_monomialFun_zero`).

## Main declarations

- `unboundedDyadicBeta`, `one_le_unboundedDyadicBeta`,
  `hasMajorantCurvature_quadPotential_unboundedDyadicBeta`.
- `not_tendsto_compoundGap_zero_of_unbounded_beta`.

## Source correspondence

- Section 4.2 (`04_convergence_proofs.tex:1–2, 497–501` of `arXiv:2512.01761v2`):
  - Standing continuity of `β, ν` alongside Assumptions `\ref{assump1}` and `\ref{assump2}`
    (`04_convergence_proofs.tex:1–2`) and compactness-continuity bounds on `K`
    (`04_convergence_proofs.tex:497–501`): `unboundedDyadicBeta`, `one_le_unboundedDyadicBeta`,
    `hasMajorantCurvature_quadPotential_unboundedDyadicBeta`,
    `not_tendsto_compoundGap_zero_of_unbounded_beta`.

## Formalization notes

See the module docstring of `Papers.arxiv_2512_01761.Convergence` and
`Papers/arxiv_2512_01761/README.md` (`## Formalization Notes`) for the positive convergence
theorems (`eventually_compoundGap_monomialFun_le`,
`exists_eventually_compoundGap_monomialFun_le_of_pos`, `tendsto_compoundGap_monomialFun_zero`)
and discussion of this necessity counterexample.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_01761

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators NNReal ENNReal

/-! ### Locally Unbounded Curvature Counterexample on `quadPotential` -/
section UnboundedBetaCounterexample

/-- Pointwise valid majorant curvature for `quadPotential` (`φ(x) = x^2 / 2`) taking steeply
growing values `1 + 2 * 4 ^ (m₀ + 3)` at the points of `dyadicTangencyPoint 0` (where `m₀` is the
least index realizing `x`) and `1` elsewhere. -/
def unboundedDyadicBeta (x : ℝ) : ℝ :=
  @dite ℝ (∃ m : ℕ, x = dyadicTangencyPoint 0 m) (Classical.propDecidable _)
    (fun hex ↦ 1 + 2 * (4 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex + 3))
    (fun _ ↦ 1)

private lemma unboundedDyadicBeta_def (x : ℝ) :
    unboundedDyadicBeta x =
      @dite ℝ (∃ m : ℕ, x = dyadicTangencyPoint 0 m) (Classical.propDecidable _)
        (fun hex ↦ 1 + 2 * (4 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex + 3))
        (fun _ ↦ 1) := rfl

/-- `1 ≤ unboundedDyadicBeta x` for every `x : ℝ`. -/
theorem one_le_unboundedDyadicBeta (x : ℝ) : 1 ≤ unboundedDyadicBeta x := by
  rw [unboundedDyadicBeta_def]
  split_ifs with hex
  · have hpos : (0 : ℝ) ≤ 2 * (4 : ℝ) ^ (@Nat.find _ (Classical.decPred _) hex + 3) := by positivity
    linarith
  · exact le_rfl

/-- `quadPotential` satisfies `HasMajorantCurvature` with `unboundedDyadicBeta`. -/
theorem hasMajorantCurvature_quadPotential_unboundedDyadicBeta :
    HasMajorantCurvature quadPotential unboundedDyadicBeta := by
  refine ⟨differentiable_quadPotential,
    fun t ↦ lt_of_lt_of_le one_pos (one_le_unboundedDyadicBeta t), fun t x ↦ ?_⟩
  simp only [quadPotential_apply, deriv_quadPotential]
  have h1 : 1 ≤ unboundedDyadicBeta t := one_le_unboundedDyadicBeta t
  have hsq : 0 ≤ (x - t) ^ 2 := sq_nonneg (x - t)
  nlinarith [show x ^ 2 / 2 = t ^ 2 / 2 + t * (x - t) + 1 / 2 * (x - t) ^ 2 by ring]

private lemma unboundedDyadicBeta_minorant_le_outside_spikes {t x : ℝ} {n : ℕ}
    (ht : t ∈ dyadicTangencySeq 0 n)
    (hx : x ∉ ⋃ m : ℕ, Set.Ioo (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3))
      (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3))) :
    gaussMinorant quadPotential unboundedDyadicBeta t x ≤
      unnormLogDensity quadPotential x * Real.exp (-1) := by
  rw [dyadicTangencySeq_def] at ht
  obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp ht
  have hex : ∃ m : ℕ, t = dyadicTangencyPoint 0 m := ⟨k, hk_eq.symm⟩
  set m₀ : ℕ := @Nat.find _ (Classical.decPred _) hex
  have hm₀_eq : t = dyadicTangencyPoint 0 m₀ := @Nat.find_spec _ (Classical.decPred _) hex
  have hβ_eq : unboundedDyadicBeta t = 1 + 2 * (4 : ℝ) ^ (m₀ + 3) := by
    simp only [unboundedDyadicBeta_def, hex, ↓reduceDIte]; rfl
  have hx_not_Ioo : x ∉ Set.Ioo (t - (1 / 2 : ℝ) ^ (m₀ + 3)) (t + (1 / 2 : ℝ) ^ (m₀ + 3)) := by
    intro hmem
    exact hx (Set.mem_iUnion.mpr ⟨m₀, hm₀_eq ▸ hmem⟩)
  have hdist_ge : (1 / 2 : ℝ) ^ (m₀ + 3) ≤ |x - t| := by
    by_contra hlt
    rw [not_le, abs_lt] at hlt
    exact hx_not_Ioo ⟨by linarith, by linarith⟩
  have hsq_ge : ((1 / 2 : ℝ) ^ (m₀ + 3)) ^ 2 ≤ (x - t) ^ 2 := by
    rw [← sq_abs (x - t)]
    exact pow_le_pow_left₀ (by positivity) hdist_ge 2
  have hprod_ge : 1 ≤ (4 : ℝ) ^ (m₀ + 3) * (x - t) ^ 2 := by
    calc (1 : ℝ) = (4 * (1 / 2 : ℝ) ^ 2) ^ (m₀ + 3) := by norm_num
      _ = (4 : ℝ) ^ (m₀ + 3) * ((1 / 2 : ℝ) ^ (m₀ + 3)) ^ 2 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 (m₀ + 3)]
      _ ≤ (4 : ℝ) ^ (m₀ + 3) * (x - t) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_ge (by positivity)
  have hβ_pos : 0 < unboundedDyadicBeta t :=
    lt_of_lt_of_le one_pos (one_le_unboundedDyadicBeta t)
  rw [gaussMinorant_eq_exp quadPotential hβ_pos x, unnormLogDensity_apply,
    quadPotential_apply, quadPotential_apply, deriv_quadPotential, ← Real.exp_add, hβ_eq]
  refine Real.exp_le_exp.mpr ?_
  have hquad : t ^ 2 / 2 + t * (x - t) + (1 + 2 * (4 : ℝ) ^ (m₀ + 3)) / 2 * (x - t) ^ 2 =
      x ^ 2 / 2 + (4 : ℝ) ^ (m₀ + 3) * (x - t) ^ 2 := by ring
  linarith

private lemma half_le_toReal_volume_outside_spikes :
    let U : Set ℝ := ⋃ m : ℕ, Set.Ioo (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3))
      (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3))
    let E : Set ℝ := Set.Icc 1 2 \ U
    MeasurableSet E ∧ volume E < ⊤ ∧ (1 / 2 : ℝ) ≤ (volume E).toReal := by
  intro U E
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  have hE_meas : MeasurableSet E := measurableSet_Icc.diff hU_meas
  have hE_sub : E ⊆ Set.Icc 1 2 := Set.sdiff_subset
  have hIcc_vol : volume (Set.Icc (1 : ℝ) 2) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have hE_lt_top : volume E < ⊤ :=
    (measure_mono hE_sub).trans_lt (by rw [hIcc_vol]; exact ENNReal.one_lt_top)
  have hterm : ∀ m : ℕ,
      volume (Set.Ioo (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3))
        (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3))) = (2⁻¹ : ℝ≥0∞) ^ (m + 2) := fun m ↦ by
    rw [Real.volume_Ioo]
    have hdiff : (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3)) -
        (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3)) = (1 / 2 : ℝ) ^ (m + 2) := by ring
    rw [hdiff, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2),
      one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hU_le : volume U ≤ (2⁻¹ : ℝ≥0∞) := by
    calc volume U
        ≤ ∑' m : ℕ, volume (Set.Ioo (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3))
            (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3))) := measure_iUnion_le _
      _ = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ (m + 2) := tsum_congr hterm
      _ = ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ 2 * (2⁻¹ : ℝ≥0∞) ^ m :=
          tsum_congr fun m ↦ by rw [pow_add, mul_comm]
      _ = (2⁻¹ : ℝ≥0∞) ^ 2 * ∑' m : ℕ, (2⁻¹ : ℝ≥0∞) ^ m := ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) ^ 2 * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = (2⁻¹ : ℝ≥0∞) := by
          rw [sq, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  have hcov : Set.Icc (1 : ℝ) 2 ⊆ E ∪ U := fun x hx ↦ by
    by_cases hxU : x ∈ U
    · exact Or.inr hxU
    · exact Or.inl ⟨hx, hxU⟩
  have h1_le : (1 : ℝ≥0∞) ≤ volume E + (2⁻¹ : ℝ≥0∞) := by
    calc (1 : ℝ≥0∞) = volume (Set.Icc (1 : ℝ) 2) := hIcc_vol.symm
      _ ≤ volume (E ∪ U) := measure_mono hcov
      _ ≤ volume E + volume U := measure_union_le E U
      _ ≤ volume E + (2⁻¹ : ℝ≥0∞) := add_le_add_right hU_le (volume E)
  have hhalf_le_E : (2⁻¹ : ℝ≥0∞) ≤ volume E := by
    have h1_eq : (1 : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) + (2⁻¹ : ℝ≥0∞) := ENNReal.inv_two_add_inv_two.symm
    rw [h1_eq] at h1_le
    exact (ENNReal.add_le_add_iff_right (by simp : (2⁻¹ : ℝ≥0∞) ≠ ⊤)).mp h1_le
  have htoReal : (1 / 2 : ℝ) ≤ (volume E).toReal := by
    have h := (ENNReal.toReal_le_toReal (by simp) hE_lt_top.ne).mpr hhalf_le_E
    simpa [one_div] using h
  exact ⟨hE_meas, hE_lt_top, htoReal⟩

/-- Sharpness and necessity of the local compact boundedness / continuity hypothesis on `β` assumed
in `04_convergence_proofs.tex:2`: dropping continuity / compact boundedness of `β` from
Assumption 1, all remaining curvature, monotonicity, and density assumptions
(`HasMajorantCurvature`, `HasMinorantCurvature`, `T 0 = {0}`, `Monotone T`, and
`Dense (⋃ n, T n)`) are still satisfied by `φ = quadPotential`, `β = unboundedDyadicBeta`,
`ν = 1`, and `T = dyadicTangencySeq 0`, yet for **every** monomial degree `k : ℕ` and
**every** `n : ℕ`, `1 / 2 * Real.exp (-2) * (1 - Real.exp (-1)) ≤ compoundGap (monomialFun k) ...`,
so `compoundGap` does **not** converge to `0` (`β` is neither compact-bounded nor continuous). -/
theorem not_tendsto_compoundGap_zero_of_unbounded_beta :
    let φ := quadPotential
    let β := unboundedDyadicBeta
    let ν : ℝ → ℝ := fun _ ↦ 1
    let T := dyadicTangencySeq 0
    ∃ hT : ∀ n : ℕ, (T n).Nonempty,
      HasMajorantCurvature φ β ∧ HasMinorantCurvature φ ν ∧
      T 0 = {0} ∧ Monotone T ∧ Dense (⋃ n : ℕ, (T n : Set ℝ)) ∧
      (∃ K : Set ℝ, IsCompact K ∧ ¬ BddAbove (β '' K)) ∧ ¬ Continuous β ∧
      (∀ (k n : ℕ),
        1 / 2 * Real.exp (-2) * (1 - Real.exp (-1)) ≤
          compoundGap (monomialFun k) φ β ν (T n) (hT n)) ∧
      ∀ k : ℕ, ¬ Tendsto (fun n : ℕ ↦ compoundGap (monomialFun k) φ β ν (T n) (hT n))
        atTop (𝓝 0) := by
  intro φ β ν T
  obtain ⟨hT0, hT, hmono, hdense⟩ := dyadicTangencySeq_spec 0
  have hβ : HasMajorantCurvature φ β := hasMajorantCurvature_quadPotential_unboundedDyadicBeta
  have hν : HasMinorantCurvature φ ν := hasMinorantCurvature_quadPotential
  obtain ⟨hE_meas, hE_lt_top, hE_vol⟩ := half_le_toReal_volume_outside_spikes
  set U : Set ℝ := ⋃ m : ℕ, Set.Ioo (dyadicTangencyPoint 0 m - (1 / 2 : ℝ) ^ (m + 3))
    (dyadicTangencyPoint 0 m + (1 / 2 : ℝ) ^ (m + 3))
  set E : Set ℝ := Set.Icc 1 2 \ U
  set c₀ : ℝ := Real.exp (-2) * (1 - Real.exp (-1))
  have h1m : 0 < 1 - Real.exp (-1 : ℝ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hc₀_pos : 0 < c₀ := mul_pos (Real.exp_pos _) h1m
  have hgap_ge : ∀ (k n : ℕ),
      1 / 2 * Real.exp (-2) * (1 - Real.exp (-1)) ≤
        compoundGap (monomialFun k) φ β ν (T n) (hT n) := fun k n ↦ by
    have hmk : AEStronglyMeasurable (monomialFun k) volume := by
      rw [monomialFun_def]; exact (continuous_pow k).aestronglyMeasurable
    have hg_int : Integrable (fun x ↦ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x) :=
      integrable_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k)
    have hpt : ∀ x ∈ E,
        c₀ ≤ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := fun x hx ↦ by
      have hx1 : 1 ≤ x := hx.1.1
      have hx2 : x ≤ 2 := hx.1.2
      have hmin_le : piecewiseMinorant φ β (T n) (hT n) x ≤
          unnormLogDensity φ x * Real.exp (-1) := by
        rw [piecewiseMinorant_apply]
        exact Finset.sup'_le (hT n) _ fun t ht ↦
          unboundedDyadicBeta_minorant_le_outside_spikes ht hx.2
      have hmaj_ge : unnormLogDensity φ x ≤ piecewiseMajorant φ ν (T n) (hT n) x :=
        unnormLogDensity_le_piecewiseMajorant hν (T n) (hT n) x
      have hpi_ge : Real.exp (-2) ≤ unnormLogDensity φ x := by
        dsimp only [φ]
        rw [unnormLogDensity_apply, quadPotential_apply]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have henv_ge : c₀ ≤ envelopeGap φ β ν (T n) (hT n) x := by
        rw [envelopeGap_apply]
        have hsub : unnormLogDensity φ x * (1 - Real.exp (-1)) ≤
            piecewiseMajorant φ ν (T n) (hT n) x - piecewiseMinorant φ β (T n) (hT n) x := by
          linarith
        exact (mul_le_mul_of_nonneg_right hpi_ge h1m.le).trans hsub
      have hpow_ge : (1 : ℝ) ≤ |monomialFun k x| := by
        rw [monomialFun_apply, abs_pow, abs_of_nonneg (by linarith)]
        exact one_le_pow₀ hx1
      calc c₀ = 1 * c₀ := (one_mul c₀).symm
        _ ≤ |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x :=
            mul_le_mul hpow_ge henv_ge hc₀_pos.le (abs_nonneg _)
    rw [compoundGap_eq_integral_abs_mul_envelopeGap hβ hν (hT n) hmk (abs_monomialFun_le k)]
    have hint_E : (1 / 2 : ℝ) * c₀ ≤
        ∫ x in E, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := by
      calc (1 / 2 : ℝ) * c₀
          ≤ (volume E).toReal * c₀ := mul_le_mul_of_nonneg_right hE_vol hc₀_pos.le
        _ = ∫ _x in E, c₀ := by
            rw [setIntegral_const, measureReal_def, smul_eq_mul]
        _ ≤ ∫ x in E, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x :=
            setIntegral_mono_on (integrableOn_const (hs := hE_lt_top.ne))
              hg_int.integrableOn hE_meas hpt
    have hE_le_univ : ∫ x in E, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x ≤
        ∫ x : ℝ, |monomialFun k x| * envelopeGap φ β ν (T n) (hT n) x := by
      conv_rhs => rw [← setIntegral_univ]
      exact setIntegral_mono_set hg_int.integrableOn
        (ae_of_all _ fun x ↦ mul_nonneg (abs_nonneg _) (envelopeGap_nonneg hβ hν _ _ x))
        (Set.subset_univ E).eventuallySubset
    dsimp only [c₀] at hint_E
    linarith
  have hnot_tendsto : ∀ k : ℕ,
      ¬ Tendsto (fun n : ℕ ↦ compoundGap (monomialFun k) φ β ν (T n) (hT n)) atTop (𝓝 0) := by
    intro k htend
    let lb : ℝ := 1 / 2 * Real.exp (-2) * (1 - Real.exp (-1))
    have hlb_pos : 0 < lb := by dsimp only [lb]; positivity
    have hev := (Metric.tendsto_atTop.mp htend) lb hlb_pos
    obtain ⟨N, hN⟩ := hev
    have hlt := hN N le_rfl
    have hge := hgap_ge k N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hlb_pos.le.trans hge)] at hlt
    dsimp only [lb] at hlt
    linarith
  have hnot_bdd : ∃ K : Set ℝ, IsCompact K ∧ ¬ BddAbove (β '' K) := by
    by_contra hall
    push Not at hall
    exact hnot_tendsto 0 (tendsto_compoundGap_monomialFun_zero hβ hν hall hT hmono hdense 0)
  have hnot_cont : ¬ Continuous β := fun hcont ↦ by
    obtain ⟨K, hK, hnb⟩ := hnot_bdd
    exact hnb (hK.bddAbove_image hcont.continuousOn)
  exact ⟨hT, hβ, hν, hT0, hmono, hdense, hnot_bdd, hnot_cont, hgap_ge, hnot_tendsto⟩

end UnboundedBetaCounterexample

end Papers.arxiv_2512_01761
