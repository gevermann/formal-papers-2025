module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Ashish Khisti, "Black-Box
   Detection of LLM-Generated Text Using Generalized Jensen-Shannon Divergence",
   arXiv:2510.07500 (v1), https://arxiv.org/abs/2510.07500. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07500.DecisionAsymptotics

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Cdf

/-!
# Errata Counterexamples and Joint Witness for Theorem D.14

Concrete `Fin 2` counterexamples refuting the literal variance scaling and internal expansion
formulas of Theorem D.14 (`thm:asymptotic-normality`), together with a simultaneous
intended-domain witness instantiating all four repaired Theorem D.14 conclusions, for
`arXiv:2510.07500v1` under standard Lean axioms.

## Main declarations

* `errata_clt_sqrt_n_scaling_counterexample`: refutation of the literal variance normalization at
  `example_paper.tex:L1872,L1887,L2053` under all standing hypotheses (for both `deltaGJS` and
  `deltaGJSUnnorm`, and for arbitrary positive variance constants).
* `errata_clt_variance_centering_counterexample`: concrete `Fin 2` counterexample exhibiting
  strict discrepancy in (a) the `π_Q` vs. `π_P` row weights at `example_paper.tex:L1901,L1954`,
  (b) the unweighted empirical trajectory sum at `example_paper.tex:L1991`, and (c) the uncentered
  lifted-edge squared norm at `example_paper.tex:L2015,L2047`.
* `exists_surpMark_asymptotic_normality_witness`: simultaneous witness for
  `deltaGJS_asymptotic_normality_H0`, `deltaGJS_asymptotic_normality_H1`,
  `deltaGJSUnnorm_asymptotic_normality_H0`, and `deltaGJSUnnorm_asymptotic_normality_H1`.

## Source correspondence

* `example_paper.tex`: Appendix D.3.3, Theorem D.14
  (`\label{thm:asymptotic-normality}`, L1867–2062; displays at `L1872,L1887,L1901,L1954,L1991`,
  `L2015,L2047,L2053`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Matrix

namespace Papers.arxiv_2510_07500

section ErrataAndWitness

private noncomputable def witnessMP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 4; 1 / 2, 1 / 2]

private noncomputable def witnessMQ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 2 : ℝ), 1 / 2; 1 / 4, 3 / 4]

private noncomputable def witnessMHat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(7 / 8 : ℝ), 1 / 8; 1 / 2, 1 / 2]

private noncomputable def witnessPiP : Fin 2 → ℝ := ![(2 / 3 : ℝ), 1 / 3]

private noncomputable def witnessPiQ : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]

private lemma witnessMP_pos (s a : Fin 2) : 0 < witnessMP s a := by
  fin_cases s <;> fin_cases a <;> norm_num [witnessMP]

private lemma witnessMQ_pos (s a : Fin 2) : 0 < witnessMQ s a := by
  fin_cases s <;> fin_cases a <;> norm_num [witnessMQ]

private lemma witnessMHat_pos (s a : Fin 2) : 0 < witnessMHat s a := by
  fin_cases s <;> fin_cases a <;> norm_num [witnessMHat]

private lemma witnessMP_stoch : IsStochasticMatrix witnessMP := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ (witnessMP_pos s a).le, fun s ↦ ?_⟩
  fin_cases s <;> norm_num [witnessMP, Fin.sum_univ_two]

private lemma witnessMQ_stoch : IsStochasticMatrix witnessMQ := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ (witnessMQ_pos s a).le, fun s ↦ ?_⟩
  fin_cases s <;> norm_num [witnessMQ, Fin.sum_univ_two]

private lemma witnessMHat_stoch : IsStochasticMatrix witnessMHat := by
  rw [isStochasticMatrix_iff]
  refine ⟨fun s a ↦ (witnessMHat_pos s a).le, fun s ↦ ?_⟩
  fin_cases s <;> norm_num [witnessMHat, Fin.sum_univ_two]

private lemma witnessMP_prim : witnessMP.IsPrimitive :=
  Matrix.IsPrimitive.mk (fun s a ↦ (witnessMP_pos s a).le)
    ⟨1, zero_lt_one, by simpa using witnessMP_pos⟩

private lemma witnessMQ_prim : witnessMQ.IsPrimitive :=
  Matrix.IsPrimitive.mk (fun s a ↦ (witnessMQ_pos s a).le)
    ⟨1, zero_lt_one, by simpa using witnessMQ_pos⟩

private lemma witnessPiP_prob : IsProbDist witnessPiP := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, by norm_num [witnessPiP, Fin.sum_univ_two]⟩
  fin_cases s <;> norm_num [witnessPiP]

private lemma witnessPiQ_prob : IsProbDist witnessPiQ := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, by norm_num [witnessPiQ, Fin.sum_univ_two]⟩
  fin_cases s <;> norm_num [witnessPiQ]

private lemma witnessPiP_stat : IsStationaryMeasure witnessMP witnessPiP := by
  rw [isStationaryMeasure_iff]; ext s
  fin_cases s <;> norm_num [Matrix.vecMul, dotProduct, witnessMP, witnessPiP, Fin.sum_univ_two]

private lemma witnessPiQ_stat : IsStationaryMeasure witnessMQ witnessPiQ := by
  rw [isStationaryMeasure_iff]; ext s
  fin_cases s <;> norm_num [Matrix.vecMul, dotProduct, witnessMQ, witnessPiQ, Fin.sum_univ_two]

private lemma witnessMP_ne_MQ : witnessMP ≠ witnessMQ := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [witnessMP, witnessMQ] at h00

private lemma witnessPiP_ne_PiQ : witnessPiP ≠ witnessPiQ := by
  intro h
  have h0 := congrFun h 0
  norm_num [witnessPiP, witnessPiQ] at h0

private lemma cdf_gaussianReal_half_lt_one :
    cdf (gaussianReal 0 1) (1 / 2) < cdf (gaussianReal 0 1) 1 := by
  have hsub : (gaussianReal 0 1).real (Set.Ioc (1 / 2) 1) =
      cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (1 / 2) :=
    (gaussianReal 0 1).measureReal_Ioc_eq_cdf_sub (by norm_num)
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc (1 / 2) 1) := by
    rw [Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Ioc (1 / 2) 1)]
    have hint_pos : 0 < ∫ x in Set.Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
      have hconst_pos : 0 < gaussianPDFReal 0 1 1 := gaussianPDFReal_pos 0 1 1 one_ne_zero
      have hle : ∫ _x in Set.Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 1 ≤
          ∫ x in Set.Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc fun x hx ↦ ?_
        rw [gaussianPDFReal_def]
        dsimp only
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hsq : x ^ 2 ≤ 1 ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
        simp only [sub_zero, NNReal.coe_one, mul_one]
        linarith
      have hconst_int : ∫ _x in Set.Ioc (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 1 =
          (1 / 2 : ℝ) * gaussianPDFReal 0 1 1 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
        norm_num
      linarith
    rw [ENNReal.toReal_ofReal hint_pos.le]
    exact hint_pos
  linarith

private lemma tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hX : TendstoInDistribution X atTop Z (fun _ ↦ P) P') (x : ℝ) :
    Tendsto (fun m ↦ P.real {ω | X m ω ≤ x}) atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  have hsSup := (ProbabilityTheory.tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
    (m := 0) (v := 1) one_ne_zero hX.forall_aemeasurable hZ).mp hX
  have hbdd (m : ℕ) : BddAbove (Set.range fun y : ℝ ↦
      |P.real {ω | X m ω ≤ y} - cdf (gaussianReal 0 1) y|) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨y, rfl⟩
    have h1 : |P.real {ω | X m ω ≤ y}| ≤ 1 := by
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq (by simp)
    have h2 : |cdf (gaussianReal 0 1) y| ≤ 1 := by
      rw [abs_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _
    linarith [abs_sub (P.real {ω | X m ω ≤ y}) (cdf (gaussianReal 0 1) y)]
  have habs : Tendsto (fun m ↦ |P.real {ω | X m ω ≤ x} - cdf (gaussianReal 0 1) x|)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ le_csSup (hbdd m) ⟨x, rfl⟩) hsSup
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs)

private lemma not_tendstoInDistribution_mul_atTop_gaussianReal
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {W : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hW : TendstoInDistribution W atTop Z (fun _ ↦ P) P')
    {c : ℕ → ℝ} (hc : Tendsto c atTop atTop) :
    ¬ TendstoInDistribution (fun m ω ↦ c m * W m ω) atTop Z (fun _ ↦ P) P' := by
  intro hS
  have hS1 := tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal hZ hS 1
  have hWh := tendsto_measureReal_le_of_tendstoInDistribution_gaussianReal hZ hW (1 / 2)
  have hev : ∀ᶠ m in atTop, P.real {ω | c m * W m ω ≤ 1} ≤ P.real {ω | W m ω ≤ 1 / 2} := by
    filter_upwards [hc.eventually (eventually_ge_atTop (2 : ℝ))] with m hm
    have hc_pos : 0 < c m := by linarith
    refine measureReal_mono fun ω hω ↦ ?_
    change c m * W m ω ≤ 1 at hω
    change W m ω ≤ 1 / 2
    have hdiv : W m ω ≤ 1 / c m := (le_div_iff₀' hc_pos).mpr hω
    have hinv : 1 / c m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm
    linarith
  have hcdf_le : cdf (gaussianReal 0 1) 1 ≤ cdf (gaussianReal 0 1) (1 / 2) :=
    le_of_tendsto_of_tendsto hS1 hWh hev
  exact not_lt_of_ge hcdf_le cdf_gaussianReal_half_lt_one

/-- Counterexample refuting the `O(1/n²)` variance normalization in the literal asymptotic
normality claim under all standing hypotheses (strictly positive primitive `Fin 2` chains with
`M_P ≠ M_Q`, `π_P ≠ π_Q`, stationary starts, exact ratio `N m / n m = α = 1`). For both
`deltaGJS` and `deltaGJSUnnorm`, and for any positive variance constants `σ₁_sq, σ₂_sq > 0`,
dividing `√(n m) * (ΔGJS_m - μ_H0)` by `√((α² / (N m)²) σ₁_sq + (1 / (n m)²) σ₂_sq)` fails to
converge in distribution to `𝒩(0, 1)`. -/
theorem errata_clt_sqrt_n_scaling_counterexample
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∃ (M_P M_Q : Matrix (Fin 2) (Fin 2) ℝ) (π_P π_Q : Fin 2 → ℝ) (α : ℝ) (N n : ℕ → ℕ)
      (hMP : IsStochasticMatrix M_P) (hMQ : IsStochasticMatrix M_Q)
      (hπP : IsProbDist π_P) (hπQ : IsProbDist π_Q),
      (∀ s a, 0 < M_P s a) ∧ M_P.IsPrimitive ∧
      (∀ s a, 0 < M_Q s a) ∧ M_Q.IsPrimitive ∧
      M_P ≠ M_Q ∧ π_P ≠ π_Q ∧
      IsStationaryMeasure M_P π_P ∧ IsStationaryMeasure M_Q π_Q ∧
      0 < α ∧ Tendsto n atTop atTop ∧ (∀ m, 0 < N m) ∧ (∀ m, 0 < n m) ∧
      (∀ m, (N m : ℝ) / (n m : ℝ) = α) ∧
      let μ_H0 := -markovGJS M_Q M_P α π_Q
      let μ_H0_unnorm := -markovGJSUnnorm M_Q M_P α π_Q
      let P_joint := (markovPathLaw hπP hMP).prod
        ((markovPathLaw hπQ hMQ).prod (markovPathLaw hπP hMP))
      μ_H0 < 0 ∧ μ_H0_unnorm < 0 ∧
      ∀ (σ₁_sq σ₂_sq : ℝ), 0 < σ₁_sq → 0 < σ₂_sq →
        let σ_lit_sq (m : ℕ) :=
          (α ^ 2 / (N m : ℝ) ^ 2) * σ₁_sq + (1 / (n m : ℝ) ^ 2) * σ₂_sq
        (∀ m, 0 < σ_lit_sq m) ∧
        ¬ TendstoInDistribution
            (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
              Real.sqrt (n m : ℝ) *
                (deltaGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                    (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                    (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                    ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                  μ_H0) / Real.sqrt (σ_lit_sq m))
            atTop Z (fun _ ↦ P_joint) P' ∧
        ¬ TendstoInDistribution
            (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
              Real.sqrt (n m : ℝ) *
                (deltaGJSUnnorm (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                    (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                    (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                    ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                  μ_H0_unnorm) / Real.sqrt (σ_lit_sq m))
            atTop Z (fun _ ↦ P_joint) P' := by
  let N : ℕ → ℕ := fun m ↦ m + 1
  have hN_top : Tendsto N atTop atTop := tendsto_add_atTop_nat 1
  have hN_pos : ∀ m, 0 < N m := fun m ↦ Nat.succ_pos m
  have hratio : ∀ m, (N m : ℝ) / (N m : ℝ) = 1 :=
    fun m ↦ div_self (Nat.cast_pos.mpr (hN_pos m)).ne'
  have hα_lim : Tendsto (fun m ↦ Real.sqrt (N m : ℝ) * ((N m : ℝ) / (N m : ℝ) - 1))
      atTop (𝓝 0) := by
    simp only [hratio, sub_self, mul_zero]; exact tendsto_const_nhds
  obtain ⟨hμ_neg, hv_pos, hclt⟩ := deltaGJS_asymptotic_normality_H0
    witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
    witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
    witnessPiP_prob witnessPiQ_prob witnessPiP_prob
    zero_lt_one hN_top hN_pos hN_pos hα_lim hZ
  obtain ⟨hμu_neg, hvu_pos, hcltu⟩ := deltaGJSUnnorm_asymptotic_normality_H0
    witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
    witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
    witnessPiP_prob witnessPiQ_prob witnessPiP_prob
    zero_lt_one hN_top hN_pos hN_pos hα_lim hZ
  refine ⟨witnessMP, witnessMQ, witnessPiP, witnessPiQ, 1, N, N,
    witnessMP_stoch, witnessMQ_stoch, witnessPiP_prob, witnessPiQ_prob,
    witnessMP_pos, witnessMP_prim, witnessMQ_pos, witnessMQ_prim,
    witnessMP_ne_MQ, witnessPiP_ne_PiQ, witnessPiP_stat, witnessPiQ_stat,
    zero_lt_one, hN_top, hN_pos, hN_pos, hratio, hμ_neg, hμu_neg, ?_⟩
  intro σ₁_sq σ₂_sq hσ₁ hσ₂
  have hsum_pos : 0 < σ₁_sq + σ₂_sq := add_pos hσ₁ hσ₂
  have hlit_eq (m : ℕ) :
      ((1 : ℝ) ^ 2 / (N m : ℝ) ^ 2) * σ₁_sq + (1 / (N m : ℝ) ^ 2) * σ₂_sq =
        (σ₁_sq + σ₂_sq) / (N m : ℝ) ^ 2 := by ring
  have hlit_pos (m : ℕ) :
      0 < ((1 : ℝ) ^ 2 / (N m : ℝ) ^ 2) * σ₁_sq + (1 / (N m : ℝ) ^ 2) * σ₂_sq := by
    rw [hlit_eq]; exact div_pos hsum_pos (sq_pos_of_pos (Nat.cast_pos.mpr (hN_pos m)))
  have hsqrt_lit (m : ℕ) :
      Real.sqrt (((1 : ℝ) ^ 2 / (N m : ℝ) ^ 2) * σ₁_sq + (1 / (N m : ℝ) ^ 2) * σ₂_sq) =
        Real.sqrt (σ₁_sq + σ₂_sq) / (N m : ℝ) := by
    rw [hlit_eq, Real.sqrt_div hsum_pos.le, Real.sqrt_sq (Nat.cast_nonneg _)]
  refine ⟨hlit_pos, ?_, ?_⟩
  · set v_H0 := (1 / (1 + 1 : ℝ) ^ 2) *
        edgeMartingaleVar witnessMQ witnessPiQ
          (fun s a ↦ gjsInfoDensityLeft (fun b ↦ witnessMQ s b) (fun b ↦ witnessMP s b) 1 a) +
      (1 / (1 + 1 : ℝ) ^ 2) *
        edgeMartingaleVar witnessMP witnessPiP
          (fun s a ↦ (witnessPiQ s / witnessPiP s) *
            gjsInfoDensityRight (fun b ↦ witnessMQ s b) (fun b ↦ witnessMP s b) 1 a)
    have hcoeff_pos : 0 < Real.sqrt v_H0 / Real.sqrt (σ₁_sq + σ₂_sq) :=
      div_pos (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr hsum_pos)
    have hc_top : Tendsto (fun m ↦ (N m : ℝ) * (Real.sqrt v_H0 / Real.sqrt (σ₁_sq + σ₂_sq)))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN_top).atTop_mul_const hcoeff_pos
    have hnot := not_tendstoInDistribution_mul_atTop_gaussianReal hZ hclt hc_top
    refine fun hbad ↦ hnot (hbad.congr (fun m ↦ .of_forall fun p ↦ ?_) .rfl)
    rw [hsqrt_lit]
    have hNp : (N m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos m)).ne'
    have hsp : Real.sqrt (σ₁_sq + σ₂_sq) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    have hvp : Real.sqrt v_H0 ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
    field_simp [hNp, hsp, hvp]
  · set v_u := (1 : ℝ) *
        edgeMartingaleVar witnessMQ witnessPiQ
          (fun s a ↦ gjsInfoDensityLeft (fun b ↦ witnessMQ s b) (fun b ↦ witnessMP s b) 1 a) +
      edgeMartingaleVar witnessMP witnessPiP
        (fun s a ↦ (witnessPiQ s / witnessPiP s) *
          gjsInfoDensityRight (fun b ↦ witnessMQ s b) (fun b ↦ witnessMP s b) 1 a)
    have hcoeff_pos : 0 < Real.sqrt v_u / Real.sqrt (σ₁_sq + σ₂_sq) :=
      div_pos (Real.sqrt_pos.mpr hvu_pos) (Real.sqrt_pos.mpr hsum_pos)
    have hc_top : Tendsto (fun m ↦ (N m : ℝ) * (Real.sqrt v_u / Real.sqrt (σ₁_sq + σ₂_sq)))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN_top).atTop_mul_const hcoeff_pos
    have hnot := not_tendstoInDistribution_mul_atTop_gaussianReal hZ hcltu hc_top
    refine fun hbad ↦ hnot (hbad.congr (fun m ↦ .of_forall fun p ↦ ?_) .rfl)
    rw [hsqrt_lit]
    have hNp : (N m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hN_pos m)).ne'
    have hsp : Real.sqrt (σ₁_sq + σ₂_sq) ≠ 0 := (Real.sqrt_pos.mpr hsum_pos).ne'
    have hvp : Real.sqrt v_u ≠ 0 := (Real.sqrt_pos.mpr hvu_pos).ne'
    field_simp [hNp, hsp, hvp]

/-- Concrete `Fin 2` counterexample refuting three internal variance/expansion formulas:
(a) the `π_Q` vs. `π_P` row-weight mismatch in the second-order Taylor linear term;
(b) the missing `π_Q / π_P` density-ratio weight in the empirical trajectory average; and
(c) the uncentered vs. centered lifted-edge squared norm (`μ₁ > 0`). -/
theorem errata_clt_variance_centering_counterexample :
    ∃ (M_P M_Q M_hat : Matrix (Fin 2) (Fin 2) ℝ) (π_P π_Q : Fin 2 → ℝ) (α : ℝ)
      (a_T : Fin 3 → Fin 2),
      IsStochasticMatrix M_P ∧ (∀ s a, 0 < M_P s a) ∧ M_P.IsPrimitive ∧
      IsStochasticMatrix M_Q ∧ (∀ s a, 0 < M_Q s a) ∧ M_Q.IsPrimitive ∧
      IsStochasticMatrix M_hat ∧ (∀ s a, 0 < M_hat s a) ∧
      M_P ≠ M_Q ∧ π_P ≠ π_Q ∧
      IsProbDist π_P ∧ IsStationaryMeasure M_P π_P ∧
      IsProbDist π_Q ∧ IsStationaryMeasure M_Q π_Q ∧
      0 < α ∧
      let ι₁ : Fin 2 → Fin 2 → ℝ :=
        fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a
      let ι₂ : Fin 2 → Fin 2 → ℝ :=
        fun s a ↦ gjsInfoDensityRight (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a
      let μ₁ : ℝ := ∑ p : Fin 2 × Fin 2, liftedEdgeStationary M_Q π_Q p * ι₁ p.1 p.2
      (∑ s : Fin 2, π_Q s * ∑ a : Fin 2, (M_hat s a - M_P s a) * ι₂ s a ≠
        ∑ s : Fin 2, π_P s * ∑ a : Fin 2, (M_hat s a - M_P s a) * ι₂ s a) ∧
      (∑ s : Fin 2, π_Q s * ∑ a : Fin 2, empTransitionMatrix a_T s a * ι₂ s a ≠
        (1 / 2 : ℝ) * ∑ t : Fin 2, ι₂ (a_T t.castSucc) (a_T t.succ)) ∧
      (0 < μ₁ ∧
        ∑ p : Fin 2 × Fin 2, liftedEdgeStationary M_Q π_Q p * (ι₁ p.1 p.2) ^ 2 ≠
          ∑ p : Fin 2 × Fin 2, liftedEdgeStationary M_Q π_Q p * (ι₁ p.1 p.2 - μ₁) ^ 2) := by
  let a_T : Fin 3 → Fin 2 := ![0, 1, 0]
  refine ⟨witnessMP, witnessMQ, witnessMHat, witnessPiP, witnessPiQ, 1, a_T,
    witnessMP_stoch, witnessMP_pos, witnessMP_prim,
    witnessMQ_stoch, witnessMQ_pos, witnessMQ_prim,
    witnessMHat_stoch, witnessMHat_pos,
    witnessMP_ne_MQ, witnessPiP_ne_PiQ,
    witnessPiP_prob, witnessPiP_stat, witnessPiQ_prob, witnessPiQ_stat, zero_lt_one, ?_, ?_, ?_⟩
  · -- (a) Row-weight mismatch between `π_Q` and `π_P` at `M_hat - M_P`
    have hι₂_00 : gjsInfoDensityRight (fun b ↦ witnessMQ 0 b) (fun b ↦ witnessMP 0 b) 1 0 =
        Real.log (6 / 5) := by
      simp only [gjsInfoDensityRight_apply, witnessMQ, witnessMP]; norm_num
    have hι₂_01 : gjsInfoDensityRight (fun b ↦ witnessMQ 0 b) (fun b ↦ witnessMP 0 b) 1 1 =
        Real.log (2 / 3) := by
      simp only [gjsInfoDensityRight_apply, witnessMQ, witnessMP]; norm_num
    have hlog_pos : 0 < Real.log (9 / 5) := Real.log_pos (by norm_num)
    have hdiff_log : Real.log (6 / 5) - Real.log (2 / 3) = Real.log (9 / 5) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    intro heq
    simp only [Fin.sum_univ_two, hι₂_00, hι₂_01] at heq
    norm_num [witnessPiQ, witnessPiP, witnessMHat, witnessMP] at heq
    linarith
  · -- (b) Empirical trajectory `a_T = ![0, 1, 0]` misses `π_Q / π_P` weight
    have hι₂_01 : gjsInfoDensityRight (fun b ↦ witnessMQ 0 b) (fun b ↦ witnessMP 0 b) 1 1 =
        Real.log (2 / 3) := by
      simp only [gjsInfoDensityRight_apply, witnessMQ, witnessMP]; norm_num
    have hι₂_10 : gjsInfoDensityRight (fun b ↦ witnessMQ 1 b) (fun b ↦ witnessMP 1 b) 1 0 =
        Real.log (4 / 3) := by
      simp only [gjsInfoDensityRight_apply, witnessMQ, witnessMP]; norm_num
    have hemp00 : empTransitionMatrix a_T 0 0 = 0 := by
      have hp : transitionPairCount a_T 0 0 = 0 := by rw [transitionPairCount_def]; decide
      rw [empTransitionMatrix_apply, hp]; norm_num
    have hemp01 : empTransitionMatrix a_T 0 1 = 1 := by
      have hp : transitionPairCount a_T 0 1 = 1 := by rw [transitionPairCount_def]; decide
      have hv : transitionVisitCount a_T 0 = 1 := by rw [transitionVisitCount_def]; decide
      rw [empTransitionMatrix_apply, hp, hv]; norm_num
    have hemp10 : empTransitionMatrix a_T 1 0 = 1 := by
      have hp : transitionPairCount a_T 1 0 = 1 := by rw [transitionPairCount_def]; decide
      have hv : transitionVisitCount a_T 1 = 1 := by rw [transitionVisitCount_def]; decide
      rw [empTransitionMatrix_apply, hp, hv]; norm_num
    have hemp11 : empTransitionMatrix a_T 1 1 = 0 := by
      have hp : transitionPairCount a_T 1 1 = 0 := by rw [transitionPairCount_def]; decide
      rw [empTransitionMatrix_apply, hp]; norm_num
    have ha0 : a_T 0 = 0 := rfl
    have ha1 : a_T 1 = 1 := rfl
    have ha2 : a_T 2 = 0 := rfl
    have hlog2 : Real.log (4 / 3) - Real.log (2 / 3) = Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    intro heq
    simp only [Fin.sum_univ_two, Fin.castSucc_zero, Fin.succ_zero_eq_one,
      Fin.castSucc_one, Fin.succ_one_eq_two, ha0, ha1, ha2,
      hemp00, hemp01, hemp10, hemp11, hι₂_01, hι₂_10] at heq
    norm_num [witnessPiQ] at heq
    linarith
  · -- (c) Uncentered vs. centered lifted-edge squared norm (`μ₁ = (1/6) * log (768/625) > 0`)
    have hι₁_00 : gjsInfoDensityLeft (fun b ↦ witnessMQ 0 b) (fun b ↦ witnessMP 0 b) 1 0 =
        Real.log (4 / 5) := by
      simp only [gjsInfoDensityLeft_apply, witnessMQ, witnessMP]; norm_num
    have hι₁_01 : gjsInfoDensityLeft (fun b ↦ witnessMQ 0 b) (fun b ↦ witnessMP 0 b) 1 1 =
        Real.log (4 / 3) := by
      simp only [gjsInfoDensityLeft_apply, witnessMQ, witnessMP]; norm_num
    have hι₁_10 : gjsInfoDensityLeft (fun b ↦ witnessMQ 1 b) (fun b ↦ witnessMP 1 b) 1 0 =
        Real.log (2 / 3) := by
      simp only [gjsInfoDensityLeft_apply, witnessMQ, witnessMP]; norm_num
    have hι₁_11 : gjsInfoDensityLeft (fun b ↦ witnessMQ 1 b) (fun b ↦ witnessMP 1 b) 1 1 =
        Real.log (6 / 5) := by
      simp only [gjsInfoDensityLeft_apply, witnessMQ, witnessMP]; norm_num
    let ι₁ : Fin 2 → Fin 2 → ℝ :=
      fun s a ↦ gjsInfoDensityLeft (fun b ↦ witnessMQ s b) (fun b ↦ witnessMP s b) 1 a
    let ν : Fin 2 × Fin 2 → ℝ := liftedEdgeStationary witnessMQ witnessPiQ
    let μ₁ : ℝ := ∑ p : Fin 2 × Fin 2, ν p * ι₁ p.1 p.2
    have hμ₁_eq : μ₁ = (1 / 6 : ℝ) * Real.log (768 / 625) := by
      have hlog_comb :
          Real.log (4 / 5) + Real.log (4 / 3) + Real.log (2 / 3) + 3 * Real.log (6 / 5) =
            Real.log (768 / 625) := by
        rw [show (3 : ℝ) * Real.log (6 / 5) = Real.log ((6 / 5 : ℝ) ^ (3 : ℕ)) by
              rw [Real.log_pow]; norm_num,
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num),
          ← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      have hsum : μ₁ = (1 / 6 : ℝ) *
          (Real.log (4 / 5) + Real.log (4 / 3) + Real.log (2 / 3) + 3 * Real.log (6 / 5)) := by
        dsimp only [μ₁, ν, ι₁]
        rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, liftedEdgeStationary_apply, hι₁_00, hι₁_01, hι₁_10, hι₁_11]
        norm_num [witnessMQ, witnessPiQ]
        ring
      rw [hsum, hlog_comb]
    have hμ₁_pos : 0 < μ₁ := by
      rw [hμ₁_eq]
      exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
    refine ⟨hμ₁_pos, ?_⟩
    have hν_sum : ∑ p : Fin 2 × Fin 2, ν p = 1 :=
      (isProbDist_liftedEdgeStationary witnessMQ_stoch witnessPiQ_prob).sum_eq_one
    have hvar_id :
        (∑ p : Fin 2 × Fin 2, ν p * (ι₁ p.1 p.2 - μ₁) ^ 2) =
          (∑ p : Fin 2 × Fin 2, ν p * (ι₁ p.1 p.2) ^ 2) - μ₁ ^ 2 := by
      calc
        ∑ p : Fin 2 × Fin 2, ν p * (ι₁ p.1 p.2 - μ₁) ^ 2
            = ∑ p : Fin 2 × Fin 2,
                (ν p * (ι₁ p.1 p.2) ^ 2 - 2 * μ₁ * (ν p * ι₁ p.1 p.2) + μ₁ ^ 2 * ν p) :=
              Finset.sum_congr rfl fun p _ ↦ by ring
        _ = (∑ p : Fin 2 × Fin 2, ν p * (ι₁ p.1 p.2) ^ 2) -
              2 * μ₁ * (∑ p : Fin 2 × Fin 2, ν p * ι₁ p.1 p.2) +
              μ₁ ^ 2 * (∑ p : Fin 2 × Fin 2, ν p) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (∑ p : Fin 2 × Fin 2, ν p * (ι₁ p.1 p.2) ^ 2) - μ₁ ^ 2 := by
            rw [hν_sum]; change _ - 2 * μ₁ * μ₁ + _ = _; ring
    intro heq
    have hsq0 : μ₁ ^ 2 = 0 := by linarith [hvar_id]
    exact hμ₁_pos.ne' (sq_eq_zero_iff.mp hsq0)

/-- Joint intended-domain witness on strictly positive primitive `Fin 2` Markov chains
(`M_P ≠ M_Q`, `π_P ≠ π_Q`, `α = 1`, `N m = n m = m + 1`) simultaneously instantiating all four
asymptotic normality theorems (`H₀` and `H₁`, normalized `deltaGJS` and unnormalized
`deltaGJSUnnorm`). -/
theorem exists_surpMark_asymptotic_normality_witness
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 1) P') :
    ∃ (M_P M_Q : Matrix (Fin 2) (Fin 2) ℝ) (π_P π_Q : Fin 2 → ℝ) (α : ℝ) (N n : ℕ → ℕ)
      (hMP : IsStochasticMatrix M_P) (hMQ : IsStochasticMatrix M_Q)
      (hπP : IsProbDist π_P) (hπQ : IsProbDist π_Q),
      (∀ s a, 0 < M_P s a) ∧ M_P.IsPrimitive ∧
      (∀ s a, 0 < M_Q s a) ∧ M_Q.IsPrimitive ∧
      M_P ≠ M_Q ∧ π_P ≠ π_Q ∧
      IsStationaryMeasure M_P π_P ∧ IsStationaryMeasure M_Q π_Q ∧
      0 < α ∧ Tendsto n atTop atTop ∧ (∀ m, 0 < N m) ∧ (∀ m, 0 < n m) ∧
      (∀ m, (N m : ℝ) / (n m : ℝ) = α) ∧
      let σ₁₀_sq := edgeMartingaleVar M_Q π_Q
        (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
      let σ₂₀_sq := edgeMartingaleVar M_P π_P
        (fun s a ↦ (π_Q s / π_P s) * gjsInfoDensityRight (fun b ↦ M_Q s b) (fun b ↦ M_P s b) α a)
      let σ₁₁_sq := edgeMartingaleVar M_P π_P
        (fun s a ↦ gjsInfoDensityLeft (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
      let σ₂₁_sq := edgeMartingaleVar M_Q π_Q
        (fun s a ↦ (π_P s / π_Q s) * gjsInfoDensityRight (fun b ↦ M_P s b) (fun b ↦ M_Q s b) α a)
      let v_H0 := (α / (1 + α) ^ 2) * σ₁₀_sq + (1 / (1 + α) ^ 2) * σ₂₀_sq
      let v_H1 := (α / (1 + α) ^ 2) * σ₁₁_sq + (1 / (1 + α) ^ 2) * σ₂₁_sq
      let vu_H0 := α * σ₁₀_sq + σ₂₀_sq
      let vu_H1 := α * σ₁₁_sq + σ₂₁_sq
      let P_H0 := (markovPathLaw hπP hMP).prod
        ((markovPathLaw hπQ hMQ).prod (markovPathLaw hπP hMP))
      let P_H1 := (markovPathLaw hπP hMP).prod
        ((markovPathLaw hπQ hMQ).prod (markovPathLaw hπQ hMQ))
      (-markovGJS M_Q M_P α π_Q < 0 ∧ 0 < v_H0 ∧
        TendstoInDistribution
          (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            Real.sqrt (n m : ℝ) *
              (deltaGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                  (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                  ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                (-markovGJS M_Q M_P α π_Q)) / Real.sqrt v_H0)
          atTop Z (fun _ ↦ P_H0) P') ∧
      (0 < markovGJS M_P M_Q α π_P ∧ 0 < v_H1 ∧
        TendstoInDistribution
          (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            Real.sqrt (n m : ℝ) *
              (deltaGJS (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                  (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                  ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                markovGJS M_P M_Q α π_P) / Real.sqrt v_H1)
          atTop Z (fun _ ↦ P_H1) P') ∧
      (-markovGJSUnnorm M_Q M_P α π_Q < 0 ∧ 0 < vu_H0 ∧
        TendstoInDistribution
          (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            Real.sqrt (n m : ℝ) *
              (deltaGJSUnnorm (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                  (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                  ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                (-markovGJSUnnorm M_Q M_P α π_Q)) / Real.sqrt vu_H0)
          atTop Z (fun _ ↦ P_H0) P') ∧
      (0 < markovGJSUnnorm M_P M_Q α π_P ∧ 0 < vu_H1 ∧
        TendstoInDistribution
          (fun m (p : (ℕ → Fin 2) × (ℕ → Fin 2) × (ℕ → Fin 2)) ↦
            Real.sqrt (n m : ℝ) *
              (deltaGJSUnnorm (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.1 i.1))
                  (empTransitionMatrix (fun i : Fin (N m + 1) ↦ p.2.1 i.1))
                  (empTransitionMatrix (fun i : Fin (n m + 1) ↦ p.2.2 i.1))
                  ((N m : ℝ) / (n m : ℝ)) π_P π_Q -
                markovGJSUnnorm M_P M_Q α π_P) / Real.sqrt vu_H1)
          atTop Z (fun _ ↦ P_H1) P') := by
  let N : ℕ → ℕ := fun m ↦ m + 1
  have hN_top : Tendsto N atTop atTop := tendsto_add_atTop_nat 1
  have hN_pos : ∀ m, 0 < N m := fun m ↦ Nat.succ_pos m
  have hratio : ∀ m, (N m : ℝ) / (N m : ℝ) = 1 :=
    fun m ↦ div_self (Nat.cast_pos.mpr (hN_pos m)).ne'
  have hα_lim : Tendsto (fun m ↦ Real.sqrt (N m : ℝ) * ((N m : ℝ) / (N m : ℝ) - 1))
      atTop (𝓝 0) := by
    simp only [hratio, sub_self, mul_zero]; exact tendsto_const_nhds
  exact ⟨witnessMP, witnessMQ, witnessPiP, witnessPiQ, 1, N, N,
    witnessMP_stoch, witnessMQ_stoch, witnessPiP_prob, witnessPiQ_prob,
    witnessMP_pos, witnessMP_prim, witnessMQ_pos, witnessMQ_prim,
    witnessMP_ne_MQ, witnessPiP_ne_PiQ, witnessPiP_stat, witnessPiQ_stat,
    zero_lt_one, hN_top, hN_pos, hN_pos, hratio,
    deltaGJS_asymptotic_normality_H0
      witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
      witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
      witnessPiP_prob witnessPiQ_prob witnessPiP_prob
      zero_lt_one hN_top hN_pos hN_pos hα_lim hZ,
    deltaGJS_asymptotic_normality_H1
      witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
      witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
      witnessPiP_prob witnessPiQ_prob witnessPiQ_prob
      zero_lt_one hN_top hN_pos hN_pos hα_lim hZ,
    deltaGJSUnnorm_asymptotic_normality_H0
      witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
      witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
      witnessPiP_prob witnessPiQ_prob witnessPiP_prob
      zero_lt_one hN_top hN_pos hN_pos hα_lim hZ,
    deltaGJSUnnorm_asymptotic_normality_H1
      witnessMP_stoch witnessMP_pos witnessMQ_stoch witnessMQ_pos witnessMP_ne_MQ
      witnessPiP_prob witnessPiP_stat witnessPiQ_prob witnessPiQ_stat
      witnessPiP_prob witnessPiQ_prob witnessPiQ_prob
      zero_lt_one hN_top hN_pos hN_pos hα_lim hZ⟩

end ErrataAndWitness

end Papers.arxiv_2510_07500
