module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wataru Nozawa, "Mean-Field Analysis and Optimal
   Control of a Dynamic Rating and Matchmaking System", arXiv:2512.22038,
   https://arxiv.org/abs/2512.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.MeasureTheory.Constructions.EuclideanSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Wasserstein Moment Lipschitz Bounds and Particle System Primitives

Formalization of the Wasserstein-2 moment Lipschitz bounds and empirical-measure foundations in
Appendix `\ref{app:propagation_of_chaos}` of Wataru Nozawa, *Mean-Field Analysis and Optimal
Control of a Dynamic Rating and Matchmaking System* (`arXiv:2512.22038`,
`main_1225.tex`), covering:
- Second-moment functionals (`meanSqRating`, `meanCrossMoment`, `ratingVar`, `skillRatingCov`,
  `skillRatingCorrOfMeasure`) and their `W₂`-Lipschitz continuity on moment-bounded sets
  (Lemma `\ref{lem:moment_w2_lip}`, `\eqref{eq:moment_lip_examples}`).
- Canonical empirical-measure error functionals (`empW2SqError`, `alphaN`), empirical `W₂`
  coupling bounds, discrete Grönwall recursion, and the interacting `N`-particle trajectory
  `particleTraj`. Exchangeability preservation and Proposition `\ref{prop:quant_poc}` are proved
  in `Papers.arxiv_2512_22038.PropagationOfChaosEstimate`.

## Main declarations (`Papers.arxiv_2512_22038.MeanFieldRating`)

* **Wasserstein distance, empirical measures, and moment functionals**:
  `w2Dist`, `w2Dist_def`, `particleEmpiricalMeasure`, `particleEmpiricalMeasure_def`,
  `particleEmpiricalMeasure_eq_empiricalMeasureOfFintype`, `particleEmpiricalMeasure_comp_perm`,
  `continuous_w2Dist_particleEmpiricalMeasure`, `empiricalCoupling`,
  `isCoupling_empiricalCoupling`, `meanSqRating`, `meanCrossMoment`, `ratingVar`,
  `skillRatingCov`, `skillRatingCorrOfMeasure`.
* **`W₂`-Lipschitz bounds for second moments (Lemma `\ref{lem:moment_w2_lip}`)**:
  `abs_meanSqRating_sub_le`, `abs_meanCrossMoment_sub_le`, `abs_ratingVar_sub_le`,
  `abs_skillRatingCov_sub_le`, `abs_skillRatingCorrOfMeasure_sub_le`.
* **Empirical-measure error, Grönwall bound, and particle trajectory**:
  `w2Dist_particleEmpiricalMeasure_sq_le`, `expected_w2Dist_sq_le_two_mul`,
  `discrete_gronwall_linear`, `empW2SqError`, `alphaN`, `integral_w2Dist_sq_eq_empW2SqError`,
  `particleTraj`, `particleTraj_zero`, `particleTraj_succ_of_lt`.

## Source correspondence

* `main_1225.tex`:
  * Appendix `\ref{app:propagation_of_chaos}`, Lemma `\ref{lem:moment_w2_lip}`
    (`\eqref{eq:moment_lip_examples}`, lines 1212–1235): `abs_meanSqRating_sub_le`,
    `abs_meanCrossMoment_sub_le`, `abs_ratingVar_sub_le`, `abs_skillRatingCov_sub_le`,
    `abs_skillRatingCorrOfMeasure_sub_le`.
  * Appendix `\ref{app:propagation_of_chaos}`, `\eqref{eq:poc_update}`, and Proposition
    `\ref{prop:quant_poc}` primitives (lines 1170–1280):
    `w2Dist_particleEmpiricalMeasure_sq_le`, `expected_w2Dist_sq_le_two_mul`,
    `discrete_gronwall_linear`, `empW2SqError`, `alphaN`, `integral_w2Dist_sq_eq_empW2SqError`,
    `particleTraj`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_22038.MeanFieldRating

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Wasserstein-2 Distance, Empirical Measures, and Second-Moment Functionals -/

/-- Real-valued `2`-Wasserstein distance `W₂(μ, ν) = (TauCeti.wassersteinEDist 2 μ ν).toReal`. -/
noncomputable def w2Dist {X : Type*} [EDist X] [MeasurableSpace X] (μ ν : Measure X) : ℝ :=
  (TauCeti.wassersteinEDist 2 μ ν).toReal

/-- Definitional unfolding of `w2Dist`. -/
theorem w2Dist_def {X : Type*} [EDist X] [MeasurableSpace X] (μ ν : Measure X) :
    w2Dist μ ν = (TauCeti.wassersteinEDist 2 μ ν).toReal := rfl

/-- Nonnegativity of `w2Dist`. -/
theorem w2Dist_nonneg {X : Type*} [EDist X] [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ w2Dist μ ν := ENNReal.toReal_nonneg

/-- Empirical probability measure `(1 / N) ∑_{i : Fin N} δ_{z i}` of an `N`-particle system. -/
noncomputable def particleEmpiricalMeasure {X : Type*} [MeasurableSpace X] {N : ℕ}
    (z : Fin N → X) : Measure X :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (z i)

/-- Definitional unfolding of `particleEmpiricalMeasure`. -/
theorem particleEmpiricalMeasure_def {X : Type*} [MeasurableSpace X] {N : ℕ} (z : Fin N → X) :
    particleEmpiricalMeasure z = (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (z i) := rfl

instance isProbabilityMeasure_particleEmpiricalMeasure {X : Type*} [MeasurableSpace X] {N : ℕ}
    [NeZero N] (z : Fin N → X) : IsProbabilityMeasure (particleEmpiricalMeasure z) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
    simp [particleEmpiricalMeasure_def, ENNReal.inv_mul_cancel hN0 hNtop]

/-- Diagonal empirical coupling `(1 / N) ∑_{i : Fin N} δ_{(z i, zbar i)}` pairing particle `i` of
`z` with particle `i` of `zbar`. -/
noncomputable def empiricalCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ}
    (z : Fin N → X) (zbar : Fin N → Y) : Measure (X × Y) :=
  (N : ℝ≥0∞)⁻¹ • ∑ i : Fin N, Measure.dirac (z i, zbar i)

/-- `empiricalCoupling z zbar` is a coupling of `particleEmpiricalMeasure z` and
`particleEmpiricalMeasure zbar`. -/
theorem isCoupling_empiricalCoupling {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {N : ℕ}
    (z : Fin N → X) (zbar : Fin N → Y) :
    TauCeti.IsCoupling (empiricalCoupling z zbar)
      (particleEmpiricalMeasure z) (particleEmpiricalMeasure zbar) := by
  refine ⟨?_, ?_⟩
  · ext s hs
    rw [Measure.fst, Measure.map_apply measurable_fst hs, empiricalCoupling,
      particleEmpiricalMeasure, smul_apply, smul_apply,
      sum_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs]
    rfl
  · ext s hs
    rw [Measure.snd, Measure.map_apply measurable_snd hs, empiricalCoupling,
      particleEmpiricalMeasure, smul_apply, smul_apply,
      sum_apply, sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs]
    rfl

/-- Second moment `𝔼_μ[X²]` of the rating coordinate `z ↦ z 1` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def meanSqRating (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ z, (z 1) ^ 2 ∂μ

/-- Cross moment `𝔼_μ[ρ X]` of skill and rating on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def meanCrossMoment (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  ∫ z, z 0 * z 1 ∂μ

/-- Rating variance `Var_μ(X)` of the second coordinate on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ratingVar (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ]

/-- Skill-rating covariance `Cov_μ(ρ, X)` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def skillRatingCov (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0, fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1; μ]

/-- Skill-rating correlation `Corr_μ(ρ, X) = Cov_μ(ρ, X) / (√Var_μ(ρ) * √Var_μ(X))`. -/
noncomputable def skillRatingCorrOfMeasure (μ : Measure (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  skillRatingCov μ /
    (Real.sqrt (Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μ]) * Real.sqrt (ratingVar μ))

/-! ### `W₂`-Lipschitz Continuity of Second-Moment Functionals (Lemma `lem:moment_w2_lip`) -/

private lemma coord_sq_le_norm_sq (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (z i) ^ 2 ≤ ‖z‖ ^ 2 := by
  have hnorm : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  fin_cases i <;> simp <;> linarith [sq_nonneg (z 0), sq_nonneg (z 1)]

private lemma memLp_coord_of_hasFiniteMoment {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (i : Fin 2) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hμ.memLp_id

private lemma integrable_coord_of_hasFiniteMoment {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (i : Fin 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) μ :=
  (memLp_coord_of_hasFiniteMoment hμ i).integrable one_le_two

private lemma integrable_coord_sq_of_hasFiniteMoment {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) (i : Fin 2) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z i) ^ 2) μ :=
  (memLp_coord_of_hasFiniteMoment hμ i).integrable_sq

private lemma integrable_cross_of_hasFiniteMoment {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) μ :=
  (memLp_coord_of_hasFiniteMoment hμ 0).integrable_mul (memLp_coord_of_hasFiniteMoment hμ 1)

private lemma exists_optimal_w2_coupling
    {μ ν : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
      TauCeti.IsCoupling π μ ν ∧ IsProbabilityMeasure π ∧
      Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        ‖p.1 - p.2‖ ^ 2) π ∧
      ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π = w2Dist μ ν ^ 2 := by
  have hcoup : ∃ π, TauCeti.IsCoupling π μ ν :=
    ⟨μ.prod ν, Measure.fst_prod, Measure.snd_prod⟩
  obtain ⟨π, hπ, heLp⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top μ ν hcoup
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    calc π univ = π.fst univ := (Measure.fst_apply MeasurableSet.univ).symm
      _ = μ univ := by rw [hπ.1]
      _ = 1 := measure_univ⟩
  have hπ_fst : TauCeti.HasFiniteMoment 2 π.fst := hπ.1 ▸ hμ
  have hπ_snd : TauCeti.HasFiniteMoment 2 π.snd := hπ.2 ▸ hν
  have hint_sq : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖ ^ 2) π :=
    TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment hπ_fst hπ_snd
  have hW_ne_top : TauCeti.wassersteinEDist 2 μ ν ≠ ∞ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ).mp hν
  have hlin : ∫⁻ p, edist p.1 p.2 ^ 2 ∂π = TauCeti.wassersteinEDist 2 μ ν ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
      (by fun_prop)] at heLp
    have hpow := congrArg (· ^ (2 : ℕ)) heLp
    simp only [ENNReal.toReal_ofNat, one_div, ENNReal.rpow_two] at hpow
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hpow
    simp only [Nat.cast_ofNat, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      ENNReal.rpow_one, eNorm_eq_self] at hpow
    exact hpow
  have hsq : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π = w2Dist μ ν ^ 2 := by
    have h1 := TauCeti.lintegral_edist_sq_eq_ofReal_integral hint_sq
    rw [hlin, ← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hW_ne_top)] at h1
    have hnonneg : 0 ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    have hreal := (ENNReal.ofReal_eq_ofReal_iff hnonneg ENNReal.toReal_nonneg).mp h1.symm
    rw [hreal, w2Dist_def, ENNReal.toReal_pow]
  exact ⟨π, hπ, hπ_prob, hint_sq, hsq⟩

private lemma integral_mul_abs_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α]
    {π : Measure α} {f g : α → ℝ} (hf_meas : AEStronglyMeasurable f π)
    (hg_meas : AEStronglyMeasurable g π) (hf_sq : Integrable (fun x ↦ f x ^ 2) π)
    (hg_sq : Integrable (fun x ↦ g x ^ 2) π) :
    ∫ x, |f x| * |g x| ∂π ≤ Real.sqrt (∫ x, f x ^ 2 ∂π) * Real.sqrt (∫ x, g x ^ 2 ∂π) := by
  have hf_lp : MemLp f 2 π := (memLp_two_iff_integrable_sq hf_meas).mpr hf_sq
  have hg_lp : MemLp g 2 π := (memLp_two_iff_integrable_sq hg_meas).mpr hg_sq
  have hfg : Integrable (fun x ↦ |f x| * |g x|) π := hf_lp.abs.integrable_mul hg_lp.abs
  set A := ∫ x, f x ^ 2 ∂π
  set B := ∫ x, g x ^ 2 ∂π
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hA0.eq_or_lt with hA | hA
  · have hae : (fun x ↦ f x ^ 2) =ᵐ[π] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf_sq).mp hA.symm
    have h0 : ∫ x, |f x| * |g x| ∂π = 0 :=
      integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
        simp [sq_eq_zero_iff.mp hx])
    rw [h0, ← hA]; simp
  · rcases hB0.eq_or_lt with hB | hB
    · have hae : (fun x ↦ g x ^ 2) =ᵐ[π] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq).mp hB.symm
      have h0 : ∫ x, |f x| * |g x| ∂π = 0 :=
        integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
          simp [sq_eq_zero_iff.mp hx])
      rw [h0, ← hB]; simp
    · set a := Real.sqrt A
      set b := Real.sqrt B
      have ha : 0 < a := Real.sqrt_pos.mpr hA
      have hb : 0 < b := Real.sqrt_pos.mpr hB
      have hpt : ∀ x, 2 * (|f x| * |g x|) / (a * b) ≤ f x ^ 2 / A + g x ^ 2 / B := fun x ↦ by
        have hsq : 0 ≤ (|f x| / a - |g x| / b) ^ 2 := sq_nonneg _
        have ha2 : a ^ 2 = A := Real.sq_sqrt hA.le
        have hb2 : b ^ 2 = B := Real.sq_sqrt hB.le
        rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs, ha2, hb2] at hsq
        have hmul : 2 * (|f x| / a) * (|g x| / b) = 2 * (|f x| * |g x|) / (a * b) := by ring
        linarith
      have hint_lhs : Integrable (fun x ↦ 2 * (|f x| * |g x|) / (a * b)) π :=
        (hfg.const_mul 2).div_const (a * b)
      have hint_rhs : Integrable (fun x ↦ f x ^ 2 / A + g x ^ 2 / B) π :=
        (hf_sq.div_const A).add (hg_sq.div_const B)
      have hint_le := integral_mono hint_lhs hint_rhs hpt
      rw [integral_div, integral_const_mul, integral_add (hf_sq.div_const A) (hg_sq.div_const B),
        integral_div, integral_div, div_self hA.ne', div_self hB.ne'] at hint_le
      rw [div_le_iff₀ (mul_pos ha hb)] at hint_le
      linarith

/-- **Lemma `lem:moment_w2_lip` (rating second moment)**:
`|𝔼_μ[X²] - 𝔼_ν[(X')²]| ≤ 2 √M · W₂(μ, ν)` whenever `𝔼_μ[‖Z‖²] ≤ M` and `𝔼_ν[‖Z'‖²] ≤ M`. -/
theorem abs_meanSqRating_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {M : ℝ} (hM_μ : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (hM_ν : ∫ z, ‖z‖ ^ 2 ∂ν ≤ M) :
    |meanSqRating μ - meanSqRating ν| ≤ 2 * Real.sqrt M * w2Dist μ ν := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM_μ
  obtain ⟨π, hπ, hπ_prob, hint_sq, hsq⟩ := exists_optimal_w2_coupling hμ hν
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 1) ^ 2) π :=
    hπ.measurePreserving_fst.integrable_comp (by fun_prop) |>.mpr
      (integrable_coord_sq_of_hasFiniteMoment hμ 1)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.2 1) ^ 2) π :=
    hπ.measurePreserving_snd.integrable_comp (by fun_prop) |>.mpr
      (integrable_coord_sq_of_hasFiniteMoment hν 1)
  have hint_diff : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 1 - p.2 1) ^ 2) π :=
    hint_sq.mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa using coord_sq_le_norm_sq (p.1 - p.2) 1)
  have hint_sum : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 1 + p.2 1) ^ 2) π :=
    ((hint1.add hint2).const_mul 2).mono' (by fun_prop) (Eventually.of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq_id : (p.1 1 + p.2 1) ^ 2 + (p.1 1 - p.2 1) ^ 2 =
          2 * ((p.1 1) ^ 2 + (p.2 1) ^ 2) := by ring
      have hge : 0 ≤ (p.1 1 - p.2 1) ^ 2 := sq_nonneg _
      dsimp only [Pi.add_apply]
      linarith)
  have hdiff_eq : meanSqRating μ - meanSqRating ν = ∫ p, ((p.1 1) ^ 2 - (p.2 1) ^ 2) ∂π := by
    rw [meanSqRating, meanSqRating,
      ← hπ.integral_comp_fst (f := fun z ↦ (z 1) ^ 2) (by fun_prop),
      ← hπ.integral_comp_snd (f := fun z ↦ (z 1) ^ 2) (by fun_prop), ← integral_sub hint1 hint2]
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt (by fun_prop) (by fun_prop) hint_diff hint_sum
  have hb1 : ∫ p, (p.1 1 - p.2 1) ^ 2 ∂π ≤ w2Dist μ ν ^ 2 := by
    rw [← hsq]
    exact integral_mono hint_diff hint_sq fun p ↦ by simpa using coord_sq_le_norm_sq (p.1 - p.2) 1
  have hb2 : ∫ p, (p.1 1 + p.2 1) ^ 2 ∂π ≤ 4 * M := by
    have hle : ∫ p, (p.1 1 + p.2 1) ^ 2 ∂π ≤ ∫ p, 2 * ((p.1 1) ^ 2 + (p.2 1) ^ 2) ∂π :=
      integral_mono hint_sum ((hint1.add hint2).const_mul 2) fun p ↦ by
        have hsq_id : (p.1 1 + p.2 1) ^ 2 + (p.1 1 - p.2 1) ^ 2 =
            2 * ((p.1 1) ^ 2 + (p.2 1) ^ 2) := by ring
        have hge : 0 ≤ (p.1 1 - p.2 1) ^ 2 := sq_nonneg _
        dsimp only [Pi.add_apply]
        linarith
    rw [integral_const_mul, integral_add hint1 hint2,
      hπ.integral_comp_fst (f := fun z ↦ (z 1) ^ 2) (by fun_prop),
      hπ.integral_comp_snd (f := fun z ↦ (z 1) ^ 2) (by fun_prop)] at hle
    have hm1 : ∫ z, (z 1) ^ 2 ∂μ ≤ M :=
      (integral_mono (integrable_coord_sq_of_hasFiniteMoment hμ 1) hμ.memLp_id.norm.integrable_sq
        fun z ↦ coord_sq_le_norm_sq z 1).trans hM_μ
    have hm2 : ∫ z, (z 1) ^ 2 ∂ν ≤ M :=
      (integral_mono (integrable_coord_sq_of_hasFiniteMoment hν 1) hν.memLp_id.norm.integrable_sq
        fun z ↦ coord_sq_le_norm_sq z 1).trans hM_ν
    linarith
  rw [hdiff_eq]
  calc |∫ p, ((p.1 1) ^ 2 - (p.2 1) ^ 2) ∂π|
      ≤ ∫ p, |(p.1 1) ^ 2 - (p.2 1) ^ 2| ∂π := abs_integral_le_integral_abs
    _ = ∫ p, |p.1 1 - p.2 1| * |p.1 1 + p.2 1| ∂π := by
        congr 1; ext p; rw [← abs_mul]; congr 1; ring
    _ ≤ Real.sqrt (∫ p, (p.1 1 - p.2 1) ^ 2 ∂π) * Real.sqrt (∫ p, (p.1 1 + p.2 1) ^ 2 ∂π) := hcs
    _ ≤ Real.sqrt (w2Dist μ ν ^ 2) * Real.sqrt (4 * M) :=
        mul_le_mul (Real.sqrt_le_sqrt hb1) (Real.sqrt_le_sqrt hb2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt M * w2Dist μ ν := by
        rw [Real.sqrt_sq (w2Dist_nonneg μ ν),
          show (4 : ℝ) * M = 2 ^ 2 * M by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]; ring

/-- **Lemma `lem:moment_w2_lip` (cross moment)**:
`|𝔼_μ[ρ X] - 𝔼_ν[ρ' X']| ≤ 2 √M · W₂(μ, ν)` whenever `𝔼_μ[‖Z‖²] ≤ M` and `𝔼_ν[‖Z'‖²] ≤ M`. -/
theorem abs_meanCrossMoment_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {M : ℝ} (hM_μ : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (hM_ν : ∫ z, ‖z‖ ^ 2 ∂ν ≤ M) :
    |meanCrossMoment μ - meanCrossMoment ν| ≤ 2 * Real.sqrt M * w2Dist μ ν := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM_μ
  obtain ⟨π, hπ, hπ_prob, hint_sq, hsq⟩ := exists_optimal_w2_coupling hμ hν
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 0 * p.1 1) π :=
    hπ.measurePreserving_fst.integrable_comp (by fun_prop) |>.mpr
      (integrable_cross_of_hasFiniteMoment hμ)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 0 * p.2 1) π :=
    hπ.measurePreserving_snd.integrable_comp (by fun_prop) |>.mpr
      (integrable_cross_of_hasFiniteMoment hν)
  have hint_g : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (p.1 1) ^ 2 + (p.2 0) ^ 2) π :=
    (hπ.measurePreserving_fst.integrable_comp (by fun_prop) |>.mpr
      (integrable_coord_sq_of_hasFiniteMoment hμ 1)).add
      (hπ.measurePreserving_snd.integrable_comp (by fun_prop) |>.mpr
        (integrable_coord_sq_of_hasFiniteMoment hν 0))
  have hdiff_eq : meanCrossMoment μ - meanCrossMoment ν =
      ∫ p, (p.1 0 * p.1 1 - p.2 0 * p.2 1) ∂π := by
    rw [meanCrossMoment, meanCrossMoment,
      ← hπ.integral_comp_fst (f := fun z ↦ z 0 * z 1) (by fun_prop),
      ← hπ.integral_comp_snd (f := fun z ↦ z 0 * z 1) (by fun_prop), ← integral_sub hint1 hint2]
  have hpt : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      |p.1 0 * p.1 1 - p.2 0 * p.2 1| ≤
        ‖p.1 - p.2‖ * Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2) := by
    intro p
    have hnorm2 : ‖p.1 - p.2‖ ^ 2 = (p.1 0 - p.2 0) ^ 2 + (p.1 1 - p.2 1) ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    have hcs_alg : (p.1 0 * p.1 1 - p.2 0 * p.2 1) ^ 2 ≤
        ‖p.1 - p.2‖ ^ 2 * ((p.1 1) ^ 2 + (p.2 0) ^ 2) := by
      rw [hnorm2]
      nlinarith [sq_nonneg ((p.1 0 - p.2 0) * p.2 0 - (p.1 1 - p.2 1) * p.1 1)]
    have hsqrt := Real.sqrt_le_sqrt hcs_alg
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt
    (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖)
    (g := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2))
    (by fun_prop) (by fun_prop) hint_sq
    (hint_g.congr (Eventually.of_forall fun p ↦ (Real.sq_sqrt (by positivity)).symm))
  have hb_g : ∫ p, Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2) ^ 2 ∂π ≤ 2 * M := by
    have hsq_g : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2) ^ 2 = (p.1 1) ^ 2 + (p.2 0) ^ 2 :=
      fun _ ↦ Real.sq_sqrt (by positivity)
    simp_rw [hsq_g]
    have hi1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (p.1 1) ^ 2) π :=
      hπ.measurePreserving_fst.integrable_comp (by fun_prop) |>.mpr
        (integrable_coord_sq_of_hasFiniteMoment hμ 1)
    have hi2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (p.2 0) ^ 2) π :=
      hπ.measurePreserving_snd.integrable_comp (by fun_prop) |>.mpr
        (integrable_coord_sq_of_hasFiniteMoment hν 0)
    rw [integral_add hi1 hi2,
      hπ.integral_comp_fst (f := fun z ↦ (z 1) ^ 2) (by fun_prop),
      hπ.integral_comp_snd (f := fun z ↦ (z 0) ^ 2) (by fun_prop)]
    have hm1 : ∫ z, (z 1) ^ 2 ∂μ ≤ M :=
      (integral_mono (integrable_coord_sq_of_hasFiniteMoment hμ 1) hμ.memLp_id.norm.integrable_sq
        fun z ↦ coord_sq_le_norm_sq z 1).trans hM_μ
    have hm2 : ∫ z, (z 0) ^ 2 ∂ν ≤ M :=
      (integral_mono (integrable_coord_sq_of_hasFiniteMoment hν 0) hν.memLp_id.norm.integrable_sq
        fun z ↦ coord_sq_le_norm_sq z 0).trans hM_ν
    linarith
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖ * Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2)) π :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hint_sq).integrable_mul
      ((memLp_two_iff_integrable_sq (by fun_prop)).mpr
        (hint_g.congr (Eventually.of_forall fun p ↦ (Real.sq_sqrt (by positivity)).symm)))
  rw [hdiff_eq]
  calc |∫ p, (p.1 0 * p.1 1 - p.2 0 * p.2 1) ∂π|
      ≤ ∫ p, |p.1 0 * p.1 1 - p.2 0 * p.2 1| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, ‖p.1 - p.2‖ * Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2) ∂π :=
        integral_mono (hint1.sub hint2).abs hint_rhs hpt
    _ = ∫ p, |‖p.1 - p.2‖| * |Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2)| ∂π := by
        congr 1; ext p; simp [abs_of_nonneg, norm_nonneg, Real.sqrt_nonneg]
    _ ≤ Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π) *
          Real.sqrt (∫ p, Real.sqrt ((p.1 1) ^ 2 + (p.2 0) ^ 2) ^ 2 ∂π) := hcs
    _ ≤ Real.sqrt (w2Dist μ ν ^ 2) * Real.sqrt (2 * M) :=
        mul_le_mul (by rw [hsq]) (Real.sqrt_le_sqrt hb_g) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (w2Dist μ ν ^ 2) * Real.sqrt (4 * M) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt M * w2Dist μ ν := by
        rw [Real.sqrt_sq (w2Dist_nonneg μ ν),
          show (4 : ℝ) * M = 2 ^ 2 * M by ring, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]; ring

private lemma abs_integral_coord_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν) (i : Fin 2) :
    |∫ z, z i ∂μ - ∫ z, z i ∂ν| ≤ w2Dist μ ν := by
  obtain ⟨π, hπ, hπ_prob, hint_sq, hsq⟩ := exists_optimal_w2_coupling hμ hν
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.1 i) π :=
    hπ.measurePreserving_fst.integrable_comp (by fun_prop) |>.mpr
      (integrable_coord_of_hasFiniteMoment hμ i)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      p.2 i) π :=
    hπ.measurePreserving_snd.integrable_comp (by fun_prop) |>.mpr
      (integrable_coord_of_hasFiniteMoment hν i)
  have hdiff_eq : ∫ z, z i ∂μ - ∫ z, z i ∂ν = ∫ p, (p.1 i - p.2 i) ∂π := by
    rw [← hπ.integral_comp_fst (f := fun z ↦ z i) (by fun_prop),
      ← hπ.integral_comp_snd (f := fun z ↦ z i) (by fun_prop),
      ← integral_sub hint1 hint2]
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt
    (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖p.1 - p.2‖)
    (g := fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
    (by fun_prop) (by fun_prop) hint_sq (by simp)
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ‖p.1 - p.2‖) π :=
    ((memLp_two_iff_integrable_sq (by fun_prop)).mpr hint_sq).integrable one_le_two
  rw [hdiff_eq]
  calc |∫ p, (p.1 i - p.2 i) ∂π|
      ≤ ∫ p, |p.1 i - p.2 i| ∂π := abs_integral_le_integral_abs
    _ ≤ ∫ p, ‖p.1 - p.2‖ ∂π := integral_mono (hint1.sub hint2).abs hint_rhs fun p ↦ by
        have h := Real.sqrt_le_sqrt (coord_sq_le_norm_sq (p.1 - p.2) i)
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h
    _ = ∫ p, |‖p.1 - p.2‖| * |(1 : ℝ)| ∂π := by
        congr 1; ext p; simp [abs_of_nonneg, norm_nonneg]
    _ ≤ Real.sqrt (∫ p, ‖p.1 - p.2‖ ^ 2 ∂π) * Real.sqrt (∫ _, (1 : ℝ) ^ 2 ∂π) := hcs
    _ = w2Dist μ ν := by
        rw [hsq, Real.sqrt_sq (w2Dist_nonneg μ ν)]; simp

private lemma abs_integral_coord_le_sqrt {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    {M : ℝ} (hM : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (i : Fin 2) :
    |∫ z, z i ∂μ| ≤ Real.sqrt M := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z i)
    (g := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ))
    (by fun_prop) (by fun_prop) (integrable_coord_sq_of_hasFiniteMoment hμ i) (by simp)
  have hm : ∫ z, (z i) ^ 2 ∂μ ≤ M :=
    (integral_mono (integrable_coord_sq_of_hasFiniteMoment hμ i) hμ.memLp_id.norm.integrable_sq
      fun z ↦ coord_sq_le_norm_sq z i).trans hM
  calc |∫ z, z i ∂μ|
      ≤ ∫ z, |z i| ∂μ := abs_integral_le_integral_abs
    _ = ∫ z, |z i| * |(1 : ℝ)| ∂μ := by congr 1; ext z; simp
    _ ≤ Real.sqrt (∫ z, (z i) ^ 2 ∂μ) * Real.sqrt (∫ _, (1 : ℝ) ^ 2 ∂μ) := hcs
    _ ≤ Real.sqrt M := by simpa using Real.sqrt_le_sqrt hm

/-- **Lemma `lem:moment_w2_lip` (variance Lipschitz bound)**:
`|Var_μ(X) - Var_ν(X')| ≤ 4 √M · W₂(μ, ν)` on `{μ : 𝔼_μ[‖Z‖²] ≤ M}`. -/
theorem abs_ratingVar_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {M : ℝ} (hM_μ : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (hM_ν : ∫ z, ‖z‖ ^ 2 ∂ν ≤ M) :
    |ratingVar μ - ratingVar ν| ≤ 4 * Real.sqrt M * w2Dist μ ν := by
  have hvar_μ : ratingVar μ = meanSqRating μ - (∫ z, z 1 ∂μ) ^ 2 := by
    rw [ratingVar, variance_eq_sub (memLp_coord_of_hasFiniteMoment hμ 1)]; rfl
  have hvar_ν : ratingVar ν = meanSqRating ν - (∫ z, z 1 ∂ν) ^ 2 := by
    rw [ratingVar, variance_eq_sub (memLp_coord_of_hasFiniteMoment hν 1)]; rfl
  have hsq_diff : |(∫ z, z 1 ∂μ) ^ 2 - (∫ z, z 1 ∂ν) ^ 2| ≤ 2 * Real.sqrt M * w2Dist μ ν := by
    rw [show (∫ z, z 1 ∂μ) ^ 2 - (∫ z, z 1 ∂ν) ^ 2 =
      (∫ z, z 1 ∂μ - ∫ z, z 1 ∂ν) * (∫ z, z 1 ∂μ + ∫ z, z 1 ∂ν) by ring, abs_mul]
    have hsum_le : |∫ z, z 1 ∂μ + ∫ z, z 1 ∂ν| ≤ 2 * Real.sqrt M := by
      linarith [abs_add_le (∫ z, z 1 ∂μ) (∫ z, z 1 ∂ν),
        abs_integral_coord_le_sqrt hμ hM_μ 1, abs_integral_coord_le_sqrt hν hM_ν 1]
    calc |∫ z, z 1 ∂μ - ∫ z, z 1 ∂ν| * |∫ z, z 1 ∂μ + ∫ z, z 1 ∂ν|
        ≤ w2Dist μ ν * (2 * Real.sqrt M) :=
          mul_le_mul (abs_integral_coord_sub_le hμ hν 1) hsum_le (abs_nonneg _) (w2Dist_nonneg μ ν)
      _ = 2 * Real.sqrt M * w2Dist μ ν := by ring
  rw [hvar_μ, hvar_ν, show (meanSqRating μ - (∫ z, z 1 ∂μ) ^ 2) -
    (meanSqRating ν - (∫ z, z 1 ∂ν) ^ 2) =
      (meanSqRating μ - meanSqRating ν) - ((∫ z, z 1 ∂μ) ^ 2 - (∫ z, z 1 ∂ν) ^ 2) by ring]
  linarith [abs_sub (meanSqRating μ - meanSqRating ν)
    ((∫ z, z 1 ∂μ) ^ 2 - (∫ z, z 1 ∂ν) ^ 2), abs_meanSqRating_sub_le hμ hν hM_μ hM_ν]

/-- **Lemma `lem:moment_w2_lip` (covariance Lipschitz bound)**:
`|Cov_μ(ρ, X) - Cov_ν(ρ', X')| ≤ 4 √M · W₂(μ, ν)` on `{μ : 𝔼_μ[‖Z‖²] ≤ M}`. -/
theorem abs_skillRatingCov_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {M : ℝ} (hM_μ : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (hM_ν : ∫ z, ‖z‖ ^ 2 ∂ν ≤ M) :
    |skillRatingCov μ - skillRatingCov ν| ≤ 4 * Real.sqrt M * w2Dist μ ν := by
  have hcov_μ : skillRatingCov μ = meanCrossMoment μ - (∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ) := by
    rw [skillRatingCov, covariance_eq_sub
      (memLp_coord_of_hasFiniteMoment hμ 0) (memLp_coord_of_hasFiniteMoment hμ 1)]; rfl
  have hcov_ν : skillRatingCov ν = meanCrossMoment ν - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν) := by
    rw [skillRatingCov, covariance_eq_sub
      (memLp_coord_of_hasFiniteMoment hν 0) (memLp_coord_of_hasFiniteMoment hν 1)]; rfl
  have hprod_diff : |(∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ) - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν)| ≤
      2 * Real.sqrt M * w2Dist μ ν := by
    rw [show (∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ) - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν) =
      (∫ z, z 0 ∂μ - ∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ) +
        (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ - ∫ z, z 1 ∂ν) by ring]
    have ht1 : |(∫ z, z 0 ∂μ - ∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ)| ≤ Real.sqrt M * w2Dist μ ν := by
      rw [abs_mul, mul_comm (Real.sqrt M)]
      exact mul_le_mul (abs_integral_coord_sub_le hμ hν 0) (abs_integral_coord_le_sqrt hμ hM_μ 1)
        (abs_nonneg _) (w2Dist_nonneg μ ν)
    have ht2 : |(∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ - ∫ z, z 1 ∂ν)| ≤ Real.sqrt M * w2Dist μ ν := by
      rw [abs_mul]
      exact mul_le_mul (abs_integral_coord_le_sqrt hν hM_ν 0) (abs_integral_coord_sub_le hμ hν 1)
        (abs_nonneg _) (Real.sqrt_nonneg _)
    linarith [abs_add_le ((∫ z, z 0 ∂μ - ∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ))
      ((∫ z, z 0 ∂ν) * (∫ z, z 1 ∂μ - ∫ z, z 1 ∂ν))]
  rw [hcov_μ, hcov_ν, show (meanCrossMoment μ - (∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ)) -
    (meanCrossMoment ν - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν)) =
      (meanCrossMoment μ - meanCrossMoment ν) -
        ((∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ) - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν)) by ring]
  linarith [abs_sub (meanCrossMoment μ - meanCrossMoment ν)
    ((∫ z, z 0 ∂μ) * (∫ z, z 1 ∂μ) - (∫ z, z 0 ∂ν) * (∫ z, z 1 ∂ν)),
    abs_meanCrossMoment_sub_le hμ hν hM_μ hM_ν]

private lemma abs_covariance_coord_le_sqrt_mul_sqrt {ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 2 ν) :
    |skillRatingCov ν| ≤
      Real.sqrt (Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; ν]) *
        Real.sqrt (ratingVar ν) := by
  have hm0 := memLp_coord_of_hasFiniteMoment hν 0
  have hm1 := memLp_coord_of_hasFiniteMoment hν 1
  have hint0 := integrable_coord_of_hasFiniteMoment hν 0
  have hint1 := integrable_coord_of_hasFiniteMoment hν 1
  have hint0_sq := integrable_coord_sq_of_hasFiniteMoment hν 0
  have hint1_sq := integrable_coord_sq_of_hasFiniteMoment hν 1
  set μ0 := ∫ z, z 0 ∂ν
  set μ1 := ∫ z, z 1 ∂ν
  have hc0_sub : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 - 2 * μ0 * z 0) ν :=
    hint0_sq.sub (hint0.const_mul (2 * μ0))
  have hc1_sub : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1) ^ 2 - 2 * μ1 * z 1) ν :=
    hint1_sq.sub (hint1.const_mul (2 * μ1))
  have hc0 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - μ0) ^ 2) ν := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - μ0) ^ 2) =
        fun z ↦ ((z 0) ^ 2 - 2 * μ0 * z 0) + μ0 ^ 2 := by ext z; ring
    rw [heq]; exact hc0_sub.add (integrable_const _)
  have hc1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - μ1) ^ 2) ν := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - μ1) ^ 2) =
        fun z ↦ ((z 1) ^ 2 - 2 * μ1 * z 1) + μ1 ^ 2 := by ext z; ring
    rw [heq]; exact hc1_sub.add (integrable_const _)
  have hvar0 : ∫ z, (z 0 - μ0) ^ 2 ∂ν = Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; ν] := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - μ0) ^ 2) =
        fun z ↦ ((z 0) ^ 2 - 2 * μ0 * z 0) + μ0 ^ 2 := by ext z; ring
    rw [heq, integral_add hc0_sub (integrable_const _),
      integral_sub hint0_sq (hint0.const_mul (2 * μ0)), integral_const_mul, integral_const,
      probReal_univ, one_smul, variance_eq_sub hm0]
    dsimp only [Pi.pow_apply, μ0]; ring
  have hvar1 : ∫ z, (z 1 - μ1) ^ 2 ∂ν = ratingVar ν := by
    have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 1 - μ1) ^ 2) =
        fun z ↦ ((z 1) ^ 2 - 2 * μ1 * z 1) + μ1 ^ 2 := by ext z; ring
    rw [heq, integral_add hc1_sub (integrable_const _),
      integral_sub hint1_sq (hint1.const_mul (2 * μ1)), integral_const_mul, integral_const,
      probReal_univ, one_smul, ratingVar, variance_eq_sub hm1]
    dsimp only [Pi.pow_apply, μ1]; ring
  have hcs := integral_mul_abs_le_sqrt_mul_sqrt
    (f := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 - μ0)
    (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 - μ1)
    (by fun_prop) (by fun_prop) hc0 hc1
  rw [hvar0, hvar1] at hcs
  calc |skillRatingCov ν|
      = |∫ z, (z 0 - μ0) * (z 1 - μ1) ∂ν| := rfl
    _ ≤ ∫ z, |(z 0 - μ0) * (z 1 - μ1)| ∂ν := abs_integral_le_integral_abs
    _ = ∫ z, |z 0 - μ0| * |z 1 - μ1| ∂ν := by congr 1; ext z; exact abs_mul _ _
    _ ≤ Real.sqrt (Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; ν]) *
          Real.sqrt (ratingVar ν) := hcs

/-- **Lemma `lem:moment_w2_lip` (correlation Lipschitz bound)**:
when `Var_μ(ρ) = Var_ν(ρ') = 1` and `Var_μ(X), Var_ν(X') ≥ v₀ > 0` on `{μ : 𝔼_μ[‖Z‖²] ≤ M}`,
`μ ↦ Corr_μ(ρ, X)` is Lipschitz in `W₂`. -/
theorem abs_skillRatingCorrOfMeasure_sub_le {μ ν : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : TauCeti.HasFiniteMoment 2 μ) (hν : TauCeti.HasFiniteMoment 2 ν)
    {M v₀ : ℝ} (hM_μ : ∫ z, ‖z‖ ^ 2 ∂μ ≤ M) (hM_ν : ∫ z, ‖z‖ ^ 2 ∂ν ≤ M)
    (hvρ_μ : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; μ] = 1)
    (hvρ_ν : Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; ν] = 1)
    (hv₀ : 0 < v₀) (hvX_μ : v₀ ≤ ratingVar μ) (hvX_ν : v₀ ≤ ratingVar ν) :
    |skillRatingCorrOfMeasure μ - skillRatingCorrOfMeasure ν| ≤
      (4 * Real.sqrt M / Real.sqrt v₀ + 2 * M / (v₀ * Real.sqrt v₀)) * w2Dist μ ν := by
  have hM0 : 0 ≤ M := (integral_nonneg fun _ ↦ sq_nonneg _).trans hM_μ
  have hsq_μ : 0 < Real.sqrt (ratingVar μ) := Real.sqrt_pos.mpr (hv₀.trans_le hvX_μ)
  have hsq_ν : 0 < Real.sqrt (ratingVar ν) := Real.sqrt_pos.mpr (hv₀.trans_le hvX_ν)
  have hsq_v₀ : 0 < Real.sqrt v₀ := Real.sqrt_pos.mpr hv₀
  have hcov_bound : |skillRatingCov ν| ≤ Real.sqrt M := by
    have hcs_cov := abs_covariance_coord_le_sqrt_mul_sqrt hν
    have hv1_le : ratingVar ν ≤ M := by
      have hvar_eq : ratingVar ν = meanSqRating ν - (∫ z, z 1 ∂ν) ^ 2 := by
        rw [ratingVar, variance_eq_sub (memLp_coord_of_hasFiniteMoment hν 1)]; rfl
      have hm1 : meanSqRating ν ≤ M :=
        (integral_mono (integrable_coord_sq_of_hasFiniteMoment hν 1) hν.memLp_id.norm.integrable_sq
          fun z ↦ coord_sq_le_norm_sq z 1).trans hM_ν
      linarith [sq_nonneg (∫ z, z 1 ∂ν)]
    calc |skillRatingCov ν|
        ≤ Real.sqrt (Var[fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0; ν]) *
            Real.sqrt (ratingVar ν) := hcs_cov
      _ = Real.sqrt (ratingVar ν) := by rw [hvρ_ν, Real.sqrt_one, one_mul]
      _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hv1_le
  have hcorr_μ : skillRatingCorrOfMeasure μ = skillRatingCov μ / Real.sqrt (ratingVar μ) := by
    simp [skillRatingCorrOfMeasure, hvρ_μ]
  have hcorr_ν : skillRatingCorrOfMeasure ν = skillRatingCov ν / Real.sqrt (ratingVar ν) := by
    simp [skillRatingCorrOfMeasure, hvρ_ν]
  rw [hcorr_μ, hcorr_ν, show skillRatingCov μ / Real.sqrt (ratingVar μ) -
    skillRatingCov ν / Real.sqrt (ratingVar ν) =
      (skillRatingCov μ - skillRatingCov ν) / Real.sqrt (ratingVar μ) +
        skillRatingCov ν * ((Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹) by ring]
  have ht1 : |(skillRatingCov μ - skillRatingCov ν) / Real.sqrt (ratingVar μ)| ≤
      (4 * Real.sqrt M / Real.sqrt v₀) * w2Dist μ ν := by
    rw [abs_div, abs_of_pos hsq_μ, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (abs_skillRatingCov_sub_le hμ hν hM_μ hM_ν) hsq_μ.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg (by positivity) (w2Dist_nonneg μ ν)) hsq_v₀
        (Real.sqrt_le_sqrt hvX_μ))
  have hinv_diff : |(Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹| ≤
      |ratingVar μ - ratingVar ν| / (2 * v₀ * Real.sqrt v₀) := by
    have hid : (Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹ =
        (ratingVar ν - ratingVar μ) /
          (Real.sqrt (ratingVar μ) * Real.sqrt (ratingVar ν) *
            (Real.sqrt (ratingVar μ) + Real.sqrt (ratingVar ν))) := by
      have hne : Real.sqrt (ratingVar μ) + Real.sqrt (ratingVar ν) ≠ 0 := by positivity
      field_simp [hsq_μ.ne', hsq_ν.ne', hne]
      nlinarith [Real.sq_sqrt (hv₀.trans_le hvX_μ).le, Real.sq_sqrt (hv₀.trans_le hvX_ν).le]
    have hden_pos : 0 < Real.sqrt (ratingVar μ) * Real.sqrt (ratingVar ν) *
        (Real.sqrt (ratingVar μ) + Real.sqrt (ratingVar ν)) := by positivity
    have hden_ge : 2 * v₀ * Real.sqrt v₀ ≤
        Real.sqrt (ratingVar μ) * Real.sqrt (ratingVar ν) *
          (Real.sqrt (ratingVar μ) + Real.sqrt (ratingVar ν)) := by
      have hm1 := Real.sqrt_le_sqrt hvX_μ
      have hm2 := Real.sqrt_le_sqrt hvX_ν
      have hprod : v₀ ≤ Real.sqrt (ratingVar μ) * Real.sqrt (ratingVar ν) := by
        calc v₀ = Real.sqrt v₀ * Real.sqrt v₀ := (Real.mul_self_sqrt hv₀.le).symm
          _ ≤ Real.sqrt (ratingVar μ) * Real.sqrt (ratingVar ν) :=
              mul_le_mul hm1 hm2 hsq_v₀.le hsq_μ.le
      nlinarith
    rw [hid, abs_div, abs_of_pos hden_pos, abs_sub_comm]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden_ge
  have ht2 : |skillRatingCov ν * ((Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹)| ≤
      (2 * M / (v₀ * Real.sqrt v₀)) * w2Dist μ ν := by
    rw [abs_mul]
    calc |skillRatingCov ν| * |(Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹|
        ≤ Real.sqrt M * (|ratingVar μ - ratingVar ν| / (2 * v₀ * Real.sqrt v₀)) :=
          mul_le_mul hcov_bound hinv_diff (abs_nonneg _) (Real.sqrt_nonneg M)
      _ ≤ Real.sqrt M * ((4 * Real.sqrt M * w2Dist μ ν) / (2 * v₀ * Real.sqrt v₀)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (abs_ratingVar_sub_le hμ hν hM_μ hM_ν) (by positivity))
            (Real.sqrt_nonneg M)
      _ = (2 * (Real.sqrt M * Real.sqrt M) / (v₀ * Real.sqrt v₀)) * w2Dist μ ν := by ring
      _ = (2 * M / (v₀ * Real.sqrt v₀)) * w2Dist μ ν := by rw [Real.mul_self_sqrt hM0]
  linarith [abs_add_le ((skillRatingCov μ - skillRatingCov ν) / Real.sqrt (ratingVar μ))
    (skillRatingCov ν * ((Real.sqrt (ratingVar μ))⁻¹ - (Real.sqrt (ratingVar ν))⁻¹))]

/-! ### Quantitative Propagation of Chaos (Proposition `prop:quant_poc`) -/

/-- Empirical `W₂²` coupling bound between two `N`-particle configurations (`0 < N`):
`W₂(μ_N(z), μ_N(zbar))² ≤ (1 / N) ∑_{i : Fin N} ‖z i - zbar i‖²`. -/
theorem w2Dist_particleEmpiricalMeasure_sq_le {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {N : ℕ} (hN : 0 < N) (z zbar : Fin N → E) :
    w2Dist (particleEmpiricalMeasure z) (particleEmpiricalMeasure zbar) ^ 2 ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, ‖z i - zbar i‖ ^ 2 := by
  have : NeZero N := ⟨hN.ne'⟩
  have hbound := TauCeti.wassersteinEDist_rpow_le_lintegral
    measurable_edist (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top
    (isCoupling_empiricalCoupling z zbar)
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hbound
  have hlin_sum : ∀ s : Finset (Fin N),
      ∫⁻ p, ENNReal.ofReal ‖p.1 - p.2‖ ^ 2 ∂∑ i ∈ s, Measure.dirac (z i, zbar i) =
        ∑ i ∈ s, ENNReal.ofReal ‖z i - zbar i‖ ^ 2 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac, ih]
  have hlin : ∫⁻ p, edist p.1 p.2 ^ 2 ∂empiricalCoupling z zbar =
      ENNReal.ofReal ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖z i - zbar i‖ ^ 2) := by
    simp only [empiricalCoupling, lintegral_smul_measure, edist_dist, dist_eq_norm,
      ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg N)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hN), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      ENNReal.ofReal_pow (norm_nonneg _), smul_eq_mul]
    rw [hlin_sum Finset.univ]
  rw [hlin] at hbound
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  have hpow_eq :
      (TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure z)
        (particleEmpiricalMeasure zbar) ^ (2 : ℕ)).toReal =
      w2Dist (particleEmpiricalMeasure z) (particleEmpiricalMeasure zbar) ^ 2 := by
    rw [ENNReal.toReal_pow, w2Dist_def]
  rw [hpow_eq, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))] at hreal
  exact hreal

private lemma hasFiniteMoment_particleEmpiricalMeasure {N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasFiniteMoment 2 (particleEmpiricalMeasure z) := by
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (0 : EuclideanSpace ℝ (Fin 2))
    (s := Finset.univ.image z) ?_
  rw [ae_iff]
  simp only [particleEmpiricalMeasure, smul_apply, sum_apply, smul_eq_mul, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.dirac_apply, Set.indicator_of_notMem]
  simp

private lemma integrable_finset_sum_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {f : Fin N → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i : Fin N, f i ω) P := by
  have h : ∀ s : Finset (Fin N), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  exact h Finset.univ

private lemma integral_finset_sum_univ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {f : Fin N → Ω → ℝ} (hf : ∀ i, Integrable (f i) P) :
    ∫ ω, ∑ i : Fin N, f i ω ∂P = ∑ i : Fin N, ∫ ω, f i ω ∂P := by
  have h_int : ∀ s : Finset (Fin N), Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a).add ih
  have h : ∀ s : Finset (Fin N), ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a) (h_int s), ih]
  exact h Finset.univ

/-- Triangle-inequality expectation split:
`𝔼[W₂(μ^N, μ)²] ≤ 2 (1/N) ∑_i 𝔼[‖Z_i - Z̄_i‖²] + 2 𝔼[W₂(μ̄^N, μ)²]`. -/
theorem expected_w2Dist_sq_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 0 < N)
    {Z Zbar : Fin N → Ω → EuclideanSpace ℝ (Fin 2)} {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [IsProbabilityMeasure μ] (hμ : TauCeti.HasFiniteMoment 2 μ)
    (hZ_int : ∀ i, Integrable (fun ω ↦ ‖Z i ω - Zbar i ω‖ ^ 2) P)
    (hW_int : Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ^ 2) P)
    (hWbar_int :
      Integrable (fun ω ↦ w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2) P) :
    ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ^ 2 ∂P ≤
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ‖Z i ω - Zbar i ω‖ ^ 2 ∂P) +
        2 * ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2 ∂P := by
  have : NeZero N := ⟨hN.ne'⟩
  have hpt : ∀ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ^ 2 ≤
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Z i ω - Zbar i ω‖ ^ 2) +
        2 * w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2 := by
    intro ω
    have htri := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
      measurable_edist one_le_two
      (particleEmpiricalMeasure (fun i ↦ Z i ω))
      (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ
    have hfin1 : TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (fun i ↦ Z i ω))
        (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist (hasFiniteMoment_particleEmpiricalMeasure (fun i ↦ Z i ω))).mp
        (hasFiniteMoment_particleEmpiricalMeasure (fun i ↦ Zbar i ω))
    have hfin2 : TauCeti.wassersteinEDist 2
        (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
        measurable_edist (hasFiniteMoment_particleEmpiricalMeasure (fun i ↦ Zbar i ω))).mp hμ
    have htri_real : w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ≤
        w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω))
          (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) +
        w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ := by
      rw [w2Dist_def, w2Dist_def, w2Dist_def, ← ENNReal.toReal_add hfin1 hfin2]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩) htri
    have hsq_split : w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ^ 2 ≤
        2 * w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω))
          (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) ^ 2 +
        2 * w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2 := by
      nlinarith [w2Dist_nonneg (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ,
        w2Dist_nonneg (particleEmpiricalMeasure (fun i ↦ Z i ω))
          (particleEmpiricalMeasure (fun i ↦ Zbar i ω)),
        w2Dist_nonneg (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ,
        sq_nonneg (w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω))
          (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) -
          w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ)]
    linarith [w2Dist_particleEmpiricalMeasure_sq_le hN (fun i ↦ Z i ω) (fun i ↦ Zbar i ω)]
  have hint_rhs : Integrable (fun ω ↦
      2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Z i ω - Zbar i ω‖ ^ 2) +
        2 * w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2) P :=
    (((integrable_finset_sum_univ hZ_int).const_mul (N : ℝ)⁻¹).const_mul 2).add
      (hWbar_int.const_mul 2)
  calc ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Z i ω)) μ ^ 2 ∂P
      ≤ ∫ ω, (2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ‖Z i ω - Zbar i ω‖ ^ 2) +
          2 * w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2) ∂P :=
        integral_mono hW_int hint_rhs hpt
    _ = 2 * ((N : ℝ)⁻¹ * ∑ i : Fin N, ∫ ω, ‖Z i ω - Zbar i ω‖ ^ 2 ∂P) +
          2 * ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2 ∂P := by
        rw [integral_add
          (((integrable_finset_sum_univ hZ_int).const_mul (N : ℝ)⁻¹).const_mul 2)
          (hWbar_int.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_finset_sum_univ hZ_int]

/-- Discrete Grönwall inequality: if `0 ≤ e t` and `e (t + 1) ≤ A * e t + B` for all `t < T`
with `0 ≤ A` and `0 ≤ B`, then `e t ≤ (1 + A) ^ T * (e 0 + B)` for all `t ≤ T`. -/
theorem discrete_gronwall_linear {T : ℕ} {e : ℕ → ℝ} {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (he0 : 0 ≤ e 0) (hrec : ∀ t, t < T → e (t + 1) ≤ A * e t + B) {t : ℕ} (ht : t ≤ T) :
    e t ≤ (1 + A) ^ T * (e 0 + B) := by
  have hstep : ∀ s, s ≤ T → e s ≤ (1 + A) ^ s * (e 0 + B) := by
    intro s hs
    induction s with
    | zero => simp [hB]
    | succ k ih =>
      have hk : k < T := Nat.lt_of_succ_le hs
      have h1 := hrec k hk
      have h2 := ih hk.le
      have hpow_ge : 1 ≤ (1 + A) ^ k := one_le_pow₀ (by linarith)
      calc e (k + 1)
          ≤ A * e k + B := h1
        _ ≤ A * ((1 + A) ^ k * (e 0 + B)) + B := by nlinarith
        _ ≤ A * ((1 + A) ^ k * (e 0 + B)) + 1 * ((1 + A) ^ k * (e 0 + B)) := by nlinarith
        _ = (1 + A) ^ (k + 1) * (e 0 + B) := by ring
  calc e t
      ≤ (1 + A) ^ t * (e 0 + B) := hstep t ht
    _ ≤ (1 + A) ^ T * (e 0 + B) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) ht) (by linarith)

/-! ### Canonical Empirical-Measure Error and `α_N(T)` -/

/-- Identification of `particleEmpiricalMeasure` with
`TauCeti.Probability.empiricalMeasureOfFintype` for `N ≠ 0`. -/
theorem particleEmpiricalMeasure_eq_empiricalMeasureOfFintype {X : Type*} [MeasurableSpace X]
    {N : ℕ} [NeZero N] (z : Fin N → X) :
    particleEmpiricalMeasure z = (TauCeti.Probability.empiricalMeasureOfFintype z : Measure X) := by
  rw [particleEmpiricalMeasure_def, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    Fintype.card_fin, Finset.smul_sum]

/-- Permutation invariance of the `N`-particle empirical measure. -/
theorem particleEmpiricalMeasure_comp_perm {X : Type*} [MeasurableSpace X] {N : ℕ}
    (z : Fin N → X) (σ : Equiv.Perm (Fin N)) :
    particleEmpiricalMeasure (fun i ↦ z (σ i)) = particleEmpiricalMeasure z := by
  simp only [particleEmpiricalMeasure_def]
  congr 1
  exact Equiv.sum_comp σ fun i ↦ Measure.dirac (z i)

/-- Continuity of the map `x ↦ W₂((1/N) ∑ δ_{x i}, μ)` on `(Fin N → EuclideanSpace ℝ (Fin 2))`. -/
theorem continuous_w2Dist_particleEmpiricalMeasure {N : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsProbabilityMeasure μ] :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin 2) ↦
      w2Dist (particleEmpiricalMeasure x) μ) := by
  rcases eq_or_ne N 0 with rfl | hN
  · have hconst : (fun x : Fin 0 → EuclideanSpace ℝ (Fin 2) ↦
        w2Dist (particleEmpiricalMeasure x) μ) =
        fun _ ↦ w2Dist (particleEmpiricalMeasure Fin.elim0) μ := by
      ext x; congr 2; ext i; exact i.elim0
    rw [hconst]
    exact continuous_const
  · have : NeZero N := ⟨hN⟩
    by_cases hμ : TauCeti.HasFiniteMoment 2 μ
    · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ ?_).continuous
      have hxy : w2Dist (particleEmpiricalMeasure x) (particleEmpiricalMeasure y) ≤ dist x y := by
        have hsq := w2Dist_particleEmpiricalMeasure_sq_le (Nat.pos_of_ne_zero hN) x y
        have hsum : ∑ i : Fin N, ‖x i - y i‖ ^ 2 ≤ (N : ℝ) * dist x y ^ 2 := by
          calc ∑ i : Fin N, ‖x i - y i‖ ^ 2
              ≤ ∑ _ : Fin N, dist x y ^ 2 := Finset.sum_le_sum fun i _ ↦ by
                have hi : ‖x i - y i‖ ≤ dist x y := by
                  rw [← dist_eq_norm]
                  exact dist_le_pi_dist x y i
                exact pow_le_pow_left₀ (norm_nonneg _) hi 2
            _ = (N : ℝ) * dist x y ^ 2 := by simp
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hsq' : w2Dist (particleEmpiricalMeasure x) (particleEmpiricalMeasure y) ^ 2 ≤
            dist x y ^ 2 := by
          calc w2Dist (particleEmpiricalMeasure x) (particleEmpiricalMeasure y) ^ 2
              ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖x i - y i‖ ^ 2 := hsq
            _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * dist x y ^ 2) :=
                mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNpos.le)
            _ = dist x y ^ 2 := by field_simp
        nlinarith [w2Dist_nonneg (particleEmpiricalMeasure x) (particleEmpiricalMeasure y),
          dist_nonneg (x := x) (y := y)]
      have htri : ∀ a b : Fin N → EuclideanSpace ℝ (Fin 2),
          w2Dist (particleEmpiricalMeasure a) μ - w2Dist (particleEmpiricalMeasure b) μ ≤
            w2Dist (particleEmpiricalMeasure a) (particleEmpiricalMeasure b) := fun a b ↦ by
        have h1 := TauCeti.wassersteinEDist_triangle (X := EuclideanSpace ℝ (Fin 2))
          measurable_edist one_le_two (particleEmpiricalMeasure a) (particleEmpiricalMeasure b) μ
        have hab : TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure a)
            (particleEmpiricalMeasure b) ≠ ∞ :=
          (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
            measurable_edist (hasFiniteMoment_particleEmpiricalMeasure a)).mp
            (hasFiniteMoment_particleEmpiricalMeasure b)
        have hbμ : TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure b) μ ≠ ∞ :=
          (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
            measurable_edist (hasFiniteMoment_particleEmpiricalMeasure b)).mp hμ
        have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hab, hbμ⟩) h1
        rw [ENNReal.toReal_add hab hbμ] at hle
        simp only [w2Dist_def]
        linarith
      have hsymm : w2Dist (particleEmpiricalMeasure y) (particleEmpiricalMeasure x) =
          w2Dist (particleEmpiricalMeasure x) (particleEmpiricalMeasure y) := by
        simp only [w2Dist_def]
        rw [TauCeti.wassersteinEDist_comm (X := EuclideanSpace ℝ (Fin 2)) measurable_edist]
      rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
      exact ⟨(htri x y).trans hxy, (htri y x).trans (hsymm.symm ▸ hxy)⟩
    · have hzero : (fun x : Fin N → EuclideanSpace ℝ (Fin 2) ↦
          w2Dist (particleEmpiricalMeasure x) μ) = fun _ ↦ 0 := by
        ext x
        have htop : TauCeti.wassersteinEDist 2 (particleEmpiricalMeasure x) μ = ∞ := by
          by_contra hne
          exact hμ ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
            measurable_edist (hasFiniteMoment_particleEmpiricalMeasure x)).mpr hne)
        rw [w2Dist_def, htop, ENNReal.toReal_top]
      rw [hzero]
      exact continuous_const

/-- Expected squared `2`-Wasserstein error `𝔼[W₂²((1/N) ∑ δ_{Z̄_i}, μ)]` of `N` i.i.d. samples
from `μ` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def empW2SqError (μ : Measure (EuclideanSpace ℝ (Fin 2))) (N : ℕ) : ℝ :=
  ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
    w2Dist (particleEmpiricalMeasure x) μ ^ 2 ∂(Measure.pi fun _ : Fin N ↦ μ)

/-- Definitional unfolding of `empW2SqError`. -/
theorem empW2SqError_def (μ : Measure (EuclideanSpace ℝ (Fin 2))) (N : ℕ) :
    empW2SqError μ N =
      ∫ x : Fin N → EuclideanSpace ℝ (Fin 2),
        w2Dist (particleEmpiricalMeasure x) μ ^ 2 ∂(Measure.pi fun _ : Fin N ↦ μ) := rfl

/-- Nonnegativity of `empW2SqError`. -/
theorem empW2SqError_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2))) (N : ℕ) :
    0 ≤ empW2SqError μ N :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Finite-horizon empirical-measure error `α_N(T) = sup_{0 ≤ t ≤ T} 𝔼[W₂²(μ̄_t^N, μ_t)]`
(Proposition `\ref{prop:quant_poc}`). -/
noncomputable def alphaN (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (T N : ℕ) : ℝ :=
  Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
    (fun t ↦ empW2SqError (μ t) N)

/-- Definitional unfolding of `alphaN`. -/
theorem alphaN_def (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (T N : ℕ) :
    alphaN μ T N =
      Finset.sup' (Finset.range (T + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ T)⟩
        (fun t ↦ empW2SqError (μ t) N) := rfl

/-- Nonnegativity of `alphaN`. -/
theorem alphaN_nonneg (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) (T N : ℕ) :
    0 ≤ alphaN μ T N :=
  (empW2SqError_nonneg (μ 0) N).trans
    (Finset.le_sup' (fun t ↦ empW2SqError (μ t) N) (Finset.mem_range.mpr (Nat.zero_lt_succ T)))

/-- Pointwise dominance `empW2SqError (μ t) N ≤ alphaN μ T N` for every `t ≤ T`. -/
theorem empW2SqError_le_alphaN (μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))) {T N t : ℕ}
    (ht : t ≤ T) :
    empW2SqError (μ t) N ≤ alphaN μ T N :=
  Finset.le_sup' (fun s ↦ empW2SqError (μ s) N) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))

/-- Upper bound criterion for `alphaN`. -/
theorem alphaN_le {μ : ℕ → Measure (EuclideanSpace ℝ (Fin 2))} {T N : ℕ} {B : ℝ}
    (hB : ∀ t ≤ T, empW2SqError (μ t) N ≤ B) :
    alphaN μ T N ≤ B :=
  Finset.sup'_le _ _ fun t ht ↦ hB t (Nat.le_of_lt_succ (Finset.mem_range.mp ht))

/-- Any probability space carrying `N` i.i.d. random variables with common law `μ` yields the
canonical expected squared empirical `W₂` error `empW2SqError μ N`. -/
theorem integral_w2Dist_sq_eq_empW2SqError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ}
    {Zbar : Fin N → Ω → EuclideanSpace ℝ (Fin 2)}
    {μ : Measure (EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure μ]
    (hZ_indep : iIndepFun Zbar P) (hZ_law : ∀ i, HasLaw (Zbar i) μ P) :
    ∫ ω, w2Dist (particleEmpiricalMeasure (fun i ↦ Zbar i ω)) μ ^ 2 ∂P =
      empW2SqError μ N := by
  have hae : ∀ i, AEMeasurable (Zbar i) P := fun i ↦ (hZ_law i).aemeasurable
  have hmap : P.map (fun ω i ↦ Zbar i ω) = Measure.pi fun _ : Fin N ↦ μ := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map hae).mp hZ_indep]
    congr 1
    funext i
    exact (hZ_law i).map_eq
  have hlaw : HasLaw (fun ω i ↦ Zbar i ω) (Measure.pi fun _ : Fin N ↦ μ) P :=
    ⟨AEMeasurable.of_eval hae, hmap⟩
  have hmeas : AEStronglyMeasurable
      (fun x : Fin N → EuclideanSpace ℝ (Fin 2) ↦ w2Dist (particleEmpiricalMeasure x) μ ^ 2)
      (Measure.pi fun _ : Fin N ↦ μ) :=
    ((continuous_w2Dist_particleEmpiricalMeasure μ).pow 2).aestronglyMeasurable
  simpa [empW2SqError_def] using hlaw.integral_comp hmeas

/-! ### Interacting Particle Trajectory and Exchangeability Preservation -/

/-- Finite-horizon interacting `N`-particle trajectory generated by `\eqref{eq:poc_update}`:
`Z_{i,t+1} = Φ_t(Z_{i,t}, μ_t^N, ε_{i,t})` for `t < T`, held constant for `t ≥ T`. -/
noncomputable def particleTraj {Ω Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ) : ℕ → Fin N → Ω → EuclideanSpace ℝ (Fin 2)
  | 0, i, ω => Z₀ ω i
  | t + 1, i, ω =>
      if h : t < T then
        Φ t (particleTraj Φ Z₀ ε t i ω)
          (particleEmpiricalMeasure (fun j ↦ particleTraj Φ Z₀ ε t j ω))
          (ε ω ⟨t, h⟩ i)
      else
        particleTraj Φ Z₀ ε t i ω

/-- Initial value of `particleTraj`. -/
@[simp]
theorem particleTraj_zero {Ω Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ) (i : Fin N) (ω : Ω) :
    particleTraj Φ Z₀ ε 0 i ω = Z₀ ω i := rfl

/-- One-step update equation `\eqref{eq:poc_update}` for `particleTraj` when `t < T`. -/
theorem particleTraj_succ_of_lt {Ω Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ) {t : ℕ} (ht : t < T) (i : Fin N) (ω : Ω) :
    particleTraj Φ Z₀ ε (t + 1) i ω =
      Φ t (particleTraj Φ Z₀ ε t i ω)
        (particleEmpiricalMeasure (fun j ↦ particleTraj Φ Z₀ ε t j ω))
        (ε ω ⟨t, ht⟩ i) := by
  simp [particleTraj, ht]

/-- Stationarity of `particleTraj` beyond the finite horizon `T`. -/
theorem particleTraj_succ_of_ge {Ω Ξ : Type*} {N T : ℕ}
    (Φ : ℕ → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) → Ξ →
      EuclideanSpace ℝ (Fin 2))
    (Z₀ : Ω → Fin N → EuclideanSpace ℝ (Fin 2))
    (ε : Ω → Fin T → Fin N → Ξ) {t : ℕ} (ht : T ≤ t) (i : Fin N) (ω : Ω) :
    particleTraj Φ Z₀ ε (t + 1) i ω = particleTraj Φ Z₀ ε t i ω := by
  simp [particleTraj, not_lt.mpr ht]

/-- Every empirical measure of `N ≥ 1` particles in `EuclideanSpace ℝ (Fin 2)` has finite second
moment. -/
theorem hasFiniteMoment_particleEmpiricalMeasure_two {N : ℕ} [NeZero N]
    (z : Fin N → EuclideanSpace ℝ (Fin 2)) :
    TauCeti.HasFiniteMoment 2 (particleEmpiricalMeasure z) :=
  hasFiniteMoment_particleEmpiricalMeasure z

end Papers.arxiv_2512_22038.MeanFieldRating
