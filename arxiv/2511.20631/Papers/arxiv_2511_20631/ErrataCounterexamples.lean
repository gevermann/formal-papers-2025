module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Ángel Morán
   Ledezma, "Hearing the Serre invariant of a compact $p$-adic analytic manifold",
   arXiv:2511.20631, https://arxiv.org/abs/2511.20631, DOI: https://doi.org/10.1002/mana.70232.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20631.PadicCharacter
public import Papers.arxiv_2511_20631.SerreSpectrumPolydisc
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.NumberTheory.Real.Irrational

/-!
# Counterexamples for Source Discrepancies and Sharpness in `arXiv:2511.20631`

This module formalizes compiling counterexamples on genuine carriers for the non-integer exponent
and wavelet phase-shift discrepancies documented in `Papers/arxiv_2511_20631/README.md`
(`## Formalization Notes`, `arXiv:2511.20631`, `SerreNumber.tex`):

1. **Non-integer exponent $s \in \mathbb{R} \setminus \mathbb{Z}$ in Theorem 4.2
   (`SerreNumber.tex` line 484)**:
   On $X = \mathbb{Z}_3 = \mathrm{DisjointPolydisc}\ (\mathbb{Q}_3)\ 1\ 1$ with inner ball
   $B = 3\mathbb{Z}_3$ and $s = 1/2$, $\lambda_\psi = \frac{2}{3} + \frac{1}{\sqrt{3}}$ is
   irrational (`¬ IsQAdicRat (ℚ_[3]) λ_ψ`), so the congruence modulo $q - 1$ requires
   $s \in \mathbb{Z}$.
2. **Positive valuation exponent $\pi^{d-1}$ instead of $\pi^{-d-1}$ in Kozyrev wavelets
   (`SerreNumber.tex` line 405)**:
   With conductor-$0$ character $\chi$ and $d \ge 1$, the phase $\varpi^{d-1}\eta(j_i)x_i$ lies in
   $\mathcal{O}_K$ on $B_d(0)$, yielding integral $q^{-nd/2} \ne 0$ (`SerreNumber.tex` line 443).

The overlapping-atlas counterexamples for the `hU` and `hcont` hypotheses (Theorem 4.2 / Remark 3.1
and Proposition 3.2) are formalized in `Papers.arxiv_2511_20631.LargestBallCounterexample` and
`Papers.arxiv_2511_20631.OffSupportCounterexample`.

## Main declarations

* `Papers.arxiv_2511_20631.counterexample_nonInteger_exponent_eigenvalue_eq`,
  `Papers.arxiv_2511_20631.counterexample_nonInteger_exponent_not_isQAdicRat`,
  `Papers.arxiv_2511_20631.counterexample_nonInteger_exponent_witness`
* `Papers.arxiv_2511_20631.rawPositiveShiftWaveletFn`,
  `Papers.arxiv_2511_20631.counterexample_positive_shift_integral_ne_zero`,
  `Papers.arxiv_2511_20631.counterexample_positive_shift_integral_padic3`
-/

public section

namespace Papers.arxiv_2511_20631

open Filter MeasureTheory Measure Set Topology ValuativeRel OpenPartialHomeomorph
open scoped BigOperators ENNReal Manifold NNReal Pointwise WithZero

/-- Borel measurable space on `ℚ_[3]` used in the counterexample constructions. -/
noncomputable local instance instMeasurableSpacePadic3 : MeasurableSpace ℚ_[3] := borel ℚ_[3]

local instance instBorelSpacePadic3 : BorelSpace ℚ_[3] := ⟨rfl⟩

/-! ### 1. Non-Integer Exponent $s = 1/2$ in Theorem 4.2 on $\mathbb{Z}_3$ -/

section NonIntegerExponentCounterexample

/-- Charted space structure on `DisjointPolydisc (ℚ_[3]) 1 1` modeled on `Fin 1 → ℚ_[3]`. -/
noncomputable local instance instChartedSpacePadic3 :
    ChartedSpace (Fin 1 → ℚ_[3]) (DisjointPolydisc (ℚ_[3]) 1 1) :=
  disjointPolydiscChartedSpace (ℚ_[3]) 1 1

local instance instHasGroupoidPadic3 :
    HasGroupoid (DisjointPolydisc (ℚ_[3]) 1 1) (analyticGroupoid (ℚ_[3]) 1) :=
  disjointPolydisc_hasGroupoid (ℚ_[3]) 1 1

private theorem padic3_largestBall_eq_univ :
    largestBall (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl)
      ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) = Set.univ := by
  rw [disjointPolydisc_largestBall_eq (ℚ_[3]) 1 1 le_rfl 0]
  refine Subset.antisymm (subset_univ _) fun p _ ↦
    ⟨disjointPolydiscChart (ℚ_[3]) 1 1 0 p, fun j ↦ by
      rw [disjointPolydiscChart_apply, Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]
      exact (p.2 j).2,
      (disjointPolydiscChart (ℚ_[3]) 1 1 0).left_inv
        ((disjointPolydiscChart_source (ℚ_[3]) 1 1 0).symm ▸ Subsingleton.elim p.1 0)⟩

private theorem padic3_pointJoin_eq_univ {y : DisjointPolydisc (ℚ_[3]) 1 1}
    (hy : y ∉ (disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1) :
    pointJoin (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl)
      ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) y = Set.univ := by
  refine Subset.antisymm (subset_univ _) fun p _ ↦ ?_
  rw [mem_pointJoin_iff]
  rintro U m ⟨_, i, a, hsub, rfl⟩ hxU hyU
  have hi0 : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i (0 : Fin 1)
  subst hi0
  have ha0 : a ∈ coordBall (ℚ_[3]) 1 0 0 := by
    simpa [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target] using
      hsub (self_mem_coordBall (ℚ_[3]) 1 a m)
  have hm_le : m ≤ 0 := by
    by_contra! hm_gt; have hm1 : (1 : ℤ) ≤ m := by omega
    obtain ⟨zy, hzy_ball, hzy_eq⟩ := hyU; obtain ⟨zx, hzx_ball, hzx_eq⟩ := hxU
    have hzx_zero : zx = 0 := funext fun k ↦ by
      have hk := congrArg (fun q : DisjointPolydisc (ℚ_[3]) 1 1 ↦ (q.2 k : ℚ_[3])) hzx_eq
      have hmem0 : zx ∈ coordBall (ℚ_[3]) 1 0 0 := by
        simpa [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target] using
          hsub hzx_ball
      simpa [disjointPolydiscEqualisingAtlas_chart,
        disjointPolydiscChart_symm_snd_of_mem (ℚ_[3]) 1 1 0 hmem0 k] using hk
    refine hy ⟨zy, fun j ↦ ?_, hzy_eq⟩
    have h0j : (0 : Fin 1 → ℚ_[3]) j - a j ∈ UnitaryDoubling.valBall (ℚ_[3]) 1 :=
      coordBall_antitone (ℚ_[3]) 1 a hm1 (hzx_zero ▸ hzx_ball) j
    simpa using UnitaryDoubling.add_mem_valBall
      (coordBall_antitone (ℚ_[3]) 1 a hm1 hzy_ball j) (UnitaryDoubling.neg_mem_valBall h0j)
  refine ⟨disjointPolydiscChart (ℚ_[3]) 1 1 0 p, ?_, (disjointPolydiscChart (ℚ_[3]) 1 1 0).left_inv
    ((disjointPolydiscChart_source (ℚ_[3]) 1 1 0).symm ▸ Subsingleton.elim p.1 0)⟩
  refine coordBall_antitone (ℚ_[3]) 1 a hm_le ?_
  rw [coordBall_zero_eq_of_mem (ℚ_[3]) ha0]
  exact fun j ↦ by
    rw [disjointPolydiscChart_apply, Pi.zero_apply, sub_zero, UnitaryDoubling.valBall_zero]
    exact (p.2 j).2

/-- **Counterexample to Theorem 4.2 for $s \in \mathbb{R} \setminus \mathbb{Z}$
(`SerreNumber.tex` line 484):** $\lambda_\psi = 2/3 + 1/\sqrt{3}$ on $\mathbb{Z}_3$ at $s = 1/2$. -/
theorem counterexample_nonInteger_exponent_eigenvalue_eq :
    waveletEigenvalue (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) (1 / 2 : ℝ)
      ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]]))
      ((disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1) =
    2 / 3 + 1 / Real.sqrt 3 := by
  let 𝒜 := disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl
  let μω := disjointPolydiscVolumeMeasure (ℚ_[3]) 1 1
  let B : Set (DisjointPolydisc (ℚ_[3]) 1 1) :=
    (disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1
  have hsub1 : coordBall (ℚ_[3]) 1 0 1 ⊆ (𝒜.chart (0 : Fin 1)).target := by
    rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target]
    exact coordBall_antitone (ℚ_[3]) 1 0 zero_le_one
  have hB_ball : IsAtlasBall (ℚ_[3]) 𝒜 B 1 := ⟨zero_le_one, (0 : Fin 1), 0, hsub1, rfl⟩
  have hB_meas : MeasurableSet B := hB_ball.measurableSet (ℚ_[3])
  have hB_vol : μω.measure.real B = 1 / 3 := by
    have hvol := measureReal_chart_coordBall_eq (ℚ_[3]) 𝒜 (0 : Fin 1) 0 1 0
      hsub1 hB_meas (fun _ _ ↦ by simp)
    rw [disjointPolydiscEqualisingAtlas_chart] at hvol
    rw [show μω.measure.real B = _ from hvol, Padic.natCard_residueField 3]; norm_num
  have huniv_vol : μω.measure.real Set.univ = 1 := by
    have hsub0 : coordBall (ℚ_[3]) 1 0 0 ⊆ (𝒜.chart (0 : Fin 1)).target := by
      rw [disjointPolydiscEqualisingAtlas_chart, disjointPolydiscChart_target]
    have h0 : IsAtlasBall (ℚ_[3]) 𝒜
        ((disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 0) 0 :=
      ⟨le_rfl, (0 : Fin 1), 0, hsub0, rfl⟩
    have huniv_eq : (disjointPolydiscChart (ℚ_[3]) 1 1 0).symm ''
        coordBall (ℚ_[3]) 1 0 0 = Set.univ :=
      (disjointPolydisc_largestBall_eq (ℚ_[3]) 1 1 le_rfl 0).symm.trans padic3_largestBall_eq_univ
    have hvol := measureReal_chart_coordBall_eq (ℚ_[3]) 𝒜 (0 : Fin 1) 0 0 0
      hsub0 (h0.measurableSet (ℚ_[3])) (fun _ _ ↦ by simp)
    rw [disjointPolydiscEqualisingAtlas_chart] at hvol
    rw [← huniv_eq, show μω.measure.real _ = _ from hvol]; norm_num
  have : IsFiniteMeasure μω.measure := μω.isFiniteMeasure
  have hdiff_vol : μω.measure.real (Set.univ \ B) = 2 / 3 := by
    rw [Measure.real, measure_sdiff (subset_univ _) hB_meas.nullMeasurableSet
        (measure_ne_top μω.measure _), ENNReal.toReal_sub_of_le (measure_mono (subset_univ _))
        (measure_ne_top μω.measure _)]
    change μω.measure.real Set.univ - μω.measure.real B = 2 / 3
    rw [huniv_vol, hB_vol]; norm_num
  have hint_ann : (∫ y in Set.univ \ B, (μω.measure.real
      (pointJoin (ℚ_[3]) 𝒜 ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) y)) ^ (-(1 / 2 : ℝ))
      ∂μω.measure) = 2 / 3 := by
    have hcongr : EqOn (fun y ↦ (μω.measure.real
        (pointJoin (ℚ_[3]) 𝒜 ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]])) y)) ^ (-(1 / 2 : ℝ)))
        (fun _ ↦ (1 : ℝ)) (Set.univ \ B) := fun y hy ↦ by
      dsimp only [𝒜]
      rw [padic3_pointJoin_eq_univ hy.2, huniv_vol, Real.one_rpow]
    rw [setIntegral_congr_fun (MeasurableSet.univ.diff hB_meas) hcongr,
      setIntegral_const, smul_eq_mul, mul_one, hdiff_vol]
  have hpow_B : (μω.measure.real B) ^ (1 - (1 / 2 : ℝ)) = 1 / Real.sqrt 3 := by
    rw [hB_vol]; norm_num [Real.sqrt_eq_rpow, Real.div_rpow]
  rw [waveletEigenvalue_def, padic3_largestBall_eq_univ, Set.sdiff_self, measureReal_empty,
    zero_add, hint_ann, hpow_B]

/-- Because `2 / 3 + 1 / Real.sqrt 3` is irrational, the wavelet eigenvalue at `s = 1/2` is not
a $3$-adic rational (`¬ IsQAdicRat (ℚ_[3]) ...`), showing that Theorem 4.2 requires `s : ℤ`. -/
theorem counterexample_nonInteger_exponent_not_isQAdicRat :
    ¬ IsQAdicRat (ℚ_[3])
      (waveletEigenvalue (ℚ_[3]) (disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl) (1 / 2 : ℝ)
        ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]]))
        ((disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1)) := by
  rw [counterexample_nonInteger_exponent_eigenvalue_eq]; rintro hrat
  obtain ⟨num, den, hnd⟩ := (isQAdicRat_def (ℚ_[3]) _).mp hrat
  let q : ℚ := (num : ℚ) / (3 : ℚ) ^ den
  have hq : (q : ℝ) = 2 / 3 + 1 / Real.sqrt 3 := by
    dsimp only [q]; rw [hnd, Padic.natCard_residueField 3]; push_cast; rfl
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hne : (q : ℝ) - 2 / 3 ≠ 0 := by
    rw [hq]
    have : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    linarith
  exact (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 3)) ⟨(q - 2 / 3)⁻¹, by
    push_cast; rw [hq]; field_simp [hne, hpos.ne']; ring⟩

/-- **Full genuine-wavelet witness for Counterexample 1 (`SerreNumber.tex` line 484):**
On `X = DisjointPolydisc (ℚ_[3]) 1 1` with `𝒜 = disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1
le_rfl`, there exist a nonzero Kozyrev wavelet `ψ` at `x = (0, 0)` supported on `B = {0} × 3ℤ_3`
such that `NerveConnected`, `IsAtlasBall (largestBall x) 0`, and
`∀ z, Δ_0^(1/2) ψ z = λ_ψ * ψ z` all hold, yet `¬ IsQAdicRat (ℚ_[3]) λ_ψ`. -/
theorem counterexample_nonInteger_exponent_witness :
    let 𝒜 := disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl
    ∃ (ψ : LocallyConstant (DisjointPolydisc (ℚ_[3]) 1 1) ℂ)
      (x : DisjointPolydisc (ℚ_[3]) 1 1)
      (B : Set (DisjointPolydisc (ℚ_[3]) 1 1)),
      Nonempty (IsKozyrevWavelet (ℚ_[3]) 𝒜 ψ x B) ∧
      NerveConnected (ℚ_[3]) 𝒜 ∧
      IsAtlasBall (ℚ_[3]) 𝒜 (largestBall (ℚ_[3]) 𝒜 x) 0 ∧
      ψ x ≠ 0 ∧
      (∀ z, vladimirovZunigaOp (ℚ_[3]) 𝒜 (1 / 2 : ℝ) ψ z =
        (waveletEigenvalue (ℚ_[3]) 𝒜 (1 / 2 : ℝ) x B : ℂ) * ψ z) ∧
      ¬ IsQAdicRat (ℚ_[3]) (waveletEigenvalue (ℚ_[3]) 𝒜 (1 / 2 : ℝ) x B) := by
  let 𝒜 := disjointPolydiscEqualisingAtlas (ℚ_[3]) 1 1 le_rfl
  have hc := (padicCanonicalAddChar_conductor_zero 3).1
  have hc_nontriv := (padicCanonicalAddChar_conductor_zero 3).2
  let ϖ : (ℚ_[3])ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hϖ : TauCeti.normalizedValuation (ℚ_[3]) ϖ = .ofAdd 1 :=
    (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd (by simp [ϖ]))
  let j : Fin 1 → 𝓀[ℚ_[3]] := fun _ ↦ 1
  have hj : j ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
  let x : DisjointPolydisc (ℚ_[3]) 1 1 := ((0 : Fin 1), (0 : Fin 1 → 𝒪[ℚ_[3]]))
  let B : Set (DisjointPolydisc (ℚ_[3]) 1 1) :=
    (disjointPolydiscChart (ℚ_[3]) 1 1 0).symm '' coordBall (ℚ_[3]) 1 0 1
  let ψ := disjointPolydiscWavelet (ℚ_[3]) hc 1 hϖ (0 : Fin 1) 0 j
  let hψ : IsKozyrevWavelet (ℚ_[3]) 𝒜 ψ x B :=
    disjointPolydiscIsKozyrevWavelet (ℚ_[3]) 1 1 le_rfl 0 hc hc_nontriv hϖ 0 1 hj
  have hU : IsAtlasBall (ℚ_[3]) 𝒜 (largestBall (ℚ_[3]) 𝒜 x) 0 :=
    disjointPolydisc_largestBall_isAtlasBall (ℚ_[3]) 1 1 le_rfl 0
  have hconn : NerveConnected (ℚ_[3]) 𝒜 := fun (i k : Fin 1) ↦ by
    obtain rfl : i = k := Subsingleton.elim i k
    exact .refl
  have heig : ∀ z, vladimirovZunigaOp (ℚ_[3]) 𝒜 (1 / 2 : ℝ) ψ z =
      (waveletEigenvalue (ℚ_[3]) 𝒜 (1 / 2 : ℝ) x B : ℂ) * ψ z :=
    vladimirovZunigaOp_forall_eq_of_pairwiseDisjoint (ℚ_[3]) 𝒜 (1 / 2 : ℝ)
      (disjointPolydiscEqualisingAtlas_pairwiseDisjoint (ℚ_[3]) 1 1 le_rfl) hψ hU
  exact ⟨ψ, x, B, ⟨hψ⟩, hconn, hU, hψ.apply_center_ne_zero (ℚ_[3]), heig,
    counterexample_nonInteger_exponent_not_isQAdicRat⟩

end NonIntegerExponentCounterexample

/-! ### 2. Positive Valuation Shift $\pi^{d-1}$ in Kozyrev Wavelets (`SerreNumber.tex` line 405) -/

section PositiveShiftWaveletCounterexample

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

/-- The unshifted wavelet formula from `SerreNumber.tex` line 405 with positive exponent `d - 1`
(for `a = 0`): $\psi^{\mathrm{raw}}_{B_d(0), j}(x) = \mu_{K^n}(B_d(0))^{-1/2}
\prod_{i=1}^n \chi(\varpi^{d - 1} \eta(j_i) x_i)\,\mathbf{1}_{B_d(0)}(x)$. -/
@[expose]
noncomputable def rawPositiveShiftWaveletFn (n : ℕ) (χ : AddChar K ℂ) (d : ℤ) (ϖ : Kˣ)
    (j : Fin n → 𝓀[K]) (x : Fin n → K) : ℂ := by
  classical
  exact if x ∈ coordBall K n 0 d then
    ((((haarProd K n).real (coordBall K n 0 d)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∏ i : Fin n, χ (((ϖ ^ (d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * x i)
  else 0

/-- **Counterexample to the $\pi^{d-1}$ phase exponent (`SerreNumber.tex` line 405):**
When $\chi$ has conductor $0$ and $d \ge 1$, the integral over $K^n$ is $q^{-nd/2} \ne 0$. -/
theorem counterexample_positive_shift_integral_ne_zero (n : ℕ) {χ : AddChar K ℂ}
    (hc : ∀ y ∈ UnitaryDoubling.valBall K 0, χ y = 1)
    {d : ℤ} (hd : 1 ≤ d) {ϖ : Kˣ} (hϖ : TauCeti.normalizedValuation K ϖ = .ofAdd 1)
    (j : Fin n → 𝓀[K]) :
    (∫ x : Fin n → K, rawPositiveShiftWaveletFn K n χ d ϖ j x ∂(haarProd K n)) =
      (((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * d / 2 : ℝ) : ℝ) : ℂ) ∧
    (∫ x : Fin n → K, rawPositiveShiftWaveletFn K n χ d ϖ j x ∂(haarProd K n)) ≠ 0 := by
  have hϖu : TauCeti.IsUniformizer K ϖ := (TauCeti.isUniformizer_def ϖ).mpr hϖ
  have hconst_on : EqOn (rawPositiveShiftWaveletFn K n χ d ϖ j)
      (fun _ ↦ ((((haarProd K n).real (coordBall K n 0 d)) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
      (coordBall K n 0 d) := fun x hx ↦ by
    classical
    simp only [rawPositiveShiftWaveletFn, hx, ↓reduceIte]
    rw [Finset.prod_eq_one fun i _ ↦ hc _ ?_, mul_one]
    have hxi : x i - 0 ∈ UnitaryDoubling.valBall K d := hx i
    rw [sub_zero, UnitaryDoubling.valBall_eq_smul_integer hϖu d, mem_smul_set] at hxi
    obtain ⟨z, hz, hzx⟩ := hxi
    rw [smul_eq_mul, ← Units.val_zpow_eq_zpow_val] at hzx
    rw [UnitaryDoubling.valBall_eq_smul_integer hϖu 0, mem_smul_set]
    have hpow : ((ϖ ^ (2 * d - 1) : Kˣ) : K) ∈ 𝒪[K] :=
      (TauCeti.mem_integer_iff_toAdd_normalizedValuation_nonneg _).mpr (by
        rw [TauCeti.normalizedValuation_zpow_of_eq_ofAdd_one hϖ, toAdd_ofAdd]; omega)
    refine ⟨((ϖ ^ (2 * d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * z,
      mul_mem (mul_mem hpow (residueSection K (j i)).2) hz, ?_⟩
    have hpow_eq : ((ϖ ^ (d - 1) : Kˣ) : K) * ((ϖ ^ d : Kˣ) : K) =
        ((ϖ ^ (2 * d - 1) : Kˣ) : K) := by rw [← Units.val_mul, ← zpow_add]; congr 2; omega
    rw [smul_eq_mul, ← Units.val_zpow_eq_zpow_val, ← hzx]
    calc
      ((ϖ ^ (0 : ℤ) : Kˣ) : K) *
            (((ϖ ^ (2 * d - 1) : Kˣ) : K) * (residueSection K (j i) : K) * z)
        = (((ϖ ^ (d - 1) : Kˣ) : K) * ((ϖ ^ d : Kˣ) : K)) *
            (residueSection K (j i) : K) * z := by
          rw [zpow_zero, Units.val_one, one_mul, hpow_eq]
      _ = ((ϖ ^ (d - 1) : Kˣ) : K) * (residueSection K (j i) : K) *
            (((ϖ ^ d : Kˣ) : K) * z) := by ring
  have hcompl_zero : ∀ x ∉ coordBall K n 0 d,
      rawPositiveShiftWaveletFn K n χ d ϖ j x = 0 := fun x hx ↦ by
    classical
    simp [rawPositiveShiftWaveletFn, hx]
  have hint : (∫ x : Fin n → K, rawPositiveShiftWaveletFn K n χ d ϖ j x ∂(haarProd K n)) =
      (((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * d / 2 : ℝ) : ℝ) : ℂ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl_zero,
      setIntegral_congr_fun (measurableSet_coordBall K n 0 d) hconst_on,
      setIntegral_const, Complex.real_smul, haarProd_real_coordBall, ← Complex.ofReal_mul]
    congr 1
    have hbase : ((Nat.card 𝓀[K] : ℝ) ^ (-(n : ℤ) * d)) =
        (Nat.card 𝓀[K] : ℝ) ^ ((-(n : ℤ) * d : ℤ) : ℝ) :=
      (Real.rpow_intCast _ _).symm
    rw [hbase, ← Real.rpow_mul (Nat.cast_nonneg _),
      ← Real.rpow_add (Nat.cast_pos.mpr Nat.card_pos)]
    congr 1; push_cast; ring
  exact ⟨hint, by
    rw [hint, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.rpow_pos_of_pos (Nat.cast_pos.mpr Nat.card_pos) _).ne'⟩

end PositiveShiftWaveletCounterexample

/-- **Unconditional concrete witness on $\mathbb{Q}_3$ for Counterexample 2:** the integral of
`rawPositiveShiftWaveletFn` over $\mathbb{Q}_3$ equals $1/\sqrt{3} \ne 0$. -/
theorem counterexample_positive_shift_integral_padic3 :
    (∫ x : Fin 1 → ℚ_[3],
      rawPositiveShiftWaveletFn (ℚ_[3]) 1 (padicCanonicalAddChar 3) 1
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) (fun _ ↦ 1) x ∂(haarProd (ℚ_[3]) 1)) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) ∧
    (∫ x : Fin 1 → ℚ_[3],
      rawPositiveShiftWaveletFn (ℚ_[3]) 1 (padicCanonicalAddChar 3) 1
        (Units.mk0 (3 : ℚ_[3]) (by norm_num)) (fun _ ↦ 1) x ∂(haarProd (ℚ_[3]) 1)) ≠ 0 := by
  let ϖ : (ℚ_[3])ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  have hϖ : TauCeti.normalizedValuation (ℚ_[3]) ϖ = .ofAdd 1 :=
    (ofAdd_toAdd _).symm.trans (congrArg Multiplicative.ofAdd (by simp [ϖ]))
  obtain ⟨hint, hne⟩ := counterexample_positive_shift_integral_ne_zero (ℚ_[3]) 1
    (padicCanonicalAddChar_conductor_zero 3).1 le_rfl hϖ (fun _ ↦ 1)
  refine ⟨?_, hne⟩
  rw [hint, Padic.natCard_residueField 3]
  congr 1
  norm_num [Real.sqrt_eq_rpow, Real.rpow_neg]

end Papers.arxiv_2511_20631
