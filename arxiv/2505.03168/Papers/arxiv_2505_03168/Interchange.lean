module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter W. Glynn, Zeyu Zheng, "Approximation
   of Markov chain expectations and the key role of stationary distribution convergence",
   arXiv:2505.03168, https://arxiv.org/abs/2505.03168, DOI:
   https://doi.org/10.1017/jpr.2026.10093. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Probability.MarkovChain.Equilibrium
public import TauCeti.Probability.MarkovChain.Stationary

/-!
# General Weak and Strong Interchange Properties for Markov Chains

This module formalizes the general measurable-space and metric-space interchange theory from
Section 1 and Section 2 of Peter W. Glynn and Zeyu Zheng, *Approximation of Markov Chain
Expectations and the Key Role of Stationary Distribution Convergence* (`arXiv:2505.03168`,
`main_in_template.tex`, lines 53–305):

1. **Integral probability metric (IPM) seminorms, weighted families, and Lipschitz families**:
   - Universal boundedness `eSupBound`, `supBound`, `IsUniversallyBounded`, signed-measure IPM
     seminorm `signedMeasureIPMSeminorm`, and two-measure IPM distance `ipmDist`, together with
     nonnegativity, symmetry, triangle inequality, `2 * supBound` probability bound, signed-measure
     difference bridge, and a concrete non-norm witness (`exists_ne_and_ipmDist_eq_zero`).
   - Weighted and unit-bounded measurable test families `weightedBoundedSet`, `unitBoundedSet`,
     `weightedIPM`, and metric Lipschitz families `lipSet` and `lipBoundedSet`.
2. **Total-variation duality, Markov transition operator, and function inclusion**:
   - Exact total-variation duality `ipmDist unitBoundedSet μ η = tvDist μ η` via Hahn decomposition,
     total-variation convergence `TendstoInTV`, transition expectation operator `kernelObsOp`,
     `HasFunctionInclusion`, automatic `unitBoundedSet` inclusion, path-law marginal identification
     `markovChainLaw_dirac_map_eval`, and monotonicity of equilibrium IPM distance along powers.
3. **General strong interchange, diagonal convergence, total-variation specialization, and lag
   covariances**:
   - Finite-horizon IPM approximation (`tendsto_ipmDist_pow_of_one_step`), uniform-in-time strong
     interchange (`tendsto_iSup_ipmDist_pow_of_interchange`), diagonal convergence along arbitrary
     diverging time scales (`tendsto_ipmDist_pow_seq_of_interchange`), total-variation strong
     interchange (`tendsto_iSup_tvDist_pow_of_interchange`), and uniform-in-`(j, m)` lag covariance
     convergence (`chainLagCov`, `tendsto_iSup_abs_cov_sub_of_interchange`).

Countable-state specializations (Scheffé's lemma, equivalence with universal diagonal convergence,
absorbing state-space truncations, weighted countable strong interchange, and the infinite-state
catastrophic-reset benchmark on `ℕ`) are developed in
`Papers.arxiv_2505_03168.CountableInterchange`.

## Main declarations

* `Papers.arxiv_2505_03168.eSupBound`, `Papers.arxiv_2505_03168.supBound`,
  `Papers.arxiv_2505_03168.IsUniversallyBounded`
* `Papers.arxiv_2505_03168.signedMeasureIPMSeminorm`, `Papers.arxiv_2505_03168.ipmDist`,
  `Papers.arxiv_2505_03168.exists_ne_and_ipmDist_eq_zero`
* `Papers.arxiv_2505_03168.weightedBoundedSet`, `Papers.arxiv_2505_03168.unitBoundedSet`,
  `Papers.arxiv_2505_03168.weightedIPM`, `Papers.arxiv_2505_03168.lipSet`,
  `Papers.arxiv_2505_03168.lipBoundedSet`
* `Papers.arxiv_2505_03168.ipmDist_unitBoundedSet_eq_tvDist`,
  `Papers.arxiv_2505_03168.TendstoInTV`,
  `Papers.arxiv_2505_03168.kernelObsOp`, `Papers.arxiv_2505_03168.HasFunctionInclusion`,
  `Papers.arxiv_2505_03168.hasFunctionInclusion_unitBoundedSet`,
  `Papers.arxiv_2505_03168.markovChainLaw_dirac_map_eval`
* `Papers.arxiv_2505_03168.ipmDist_pow_succ_invariant_le`,
  `Papers.arxiv_2505_03168.antitone_ipmDist_pow_invariant`,
  `Papers.arxiv_2505_03168.tendsto_ipmDist_pow_of_one_step`,
  `Papers.arxiv_2505_03168.tendsto_iSup_ipmDist_pow_of_interchange`,
  `Papers.arxiv_2505_03168.tendsto_ipmDist_pow_seq_of_interchange`,
  `Papers.arxiv_2505_03168.tendsto_iSup_tvDist_pow_of_interchange`
* `Papers.arxiv_2505_03168.chainLagCov`,
  `Papers.arxiv_2505_03168.tendsto_iSup_abs_cov_sub_of_interchange`

## Source correspondence

* `main_in_template.tex` (`arXiv:2505.03168`):
  - Section 1, uniform lag-`m` covariance convergence under strong interchange (lines 102–103):
    `chainLagCov`, `tendsto_iSup_abs_cov_sub_of_interchange`.
  - Section 2, IPM seminorm, universal boundedness, weighted/unit sets, Remark 2.1, and Remark 2.2
    (lines 120–142): `eSupBound`, `supBound`, `IsUniversallyBounded`, `signedMeasureIPMSeminorm`,
    `ipmDist`, `exists_ne_and_ipmDist_eq_zero`, `weightedBoundedSet`, `unitBoundedSet`,
    `weightedIPM`, `ipmDist_unitBoundedSet_eq_tvDist`, `weightedIPM_one_eq_tvDist`, `TendstoInTV`,
    `kernelObsOp`, `HasFunctionInclusion`, `hasFunctionInclusion_unitBoundedSet`,
    `markovChainLaw_dirac_map_eval`.
  - Section 2, Theorem 1, Eq. `(2.1)`–`(2.2)`, and diagonal convergence (lines 144–225):
    `ipmDist_pow_succ_invariant_le`, `antitone_ipmDist_pow_invariant`,
    `tendsto_ipmDist_pow_of_one_step`, `tendsto_iSup_ipmDist_pow_of_interchange`,
    `tendsto_ipmDist_pow_seq_of_interchange`.
  - Section 2, Proposition 1 and bounded Lipschitz families `Lip(r)` / `Lip_b(r)`
    (lines 228–242, 299–305): `tendsto_iSup_tvDist_pow_of_interchange`, `lipSet`, `lipBoundedSet`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_03168

/-! ### 1. Universal Boundedness, IPM Seminorm, Weighted Families, and Lipschitz Families -/

section UniversalBoundedness

variable {S : Type*}

/-- Extended supremum bound `⨆ f : ℱ, ⨆ x : S, ‖f.1 x‖₊` of a family `ℱ` of real-valued
functions. -/
def eSupBound (ℱ : Set (S → ℝ)) : ℝ≥0∞ :=
  ⨆ f : ℱ, ⨆ x : S, (‖f.1 x‖₊ : ℝ≥0∞)

theorem eSupBound_def (ℱ : Set (S → ℝ)) :
    eSupBound ℱ = ⨆ f : ℱ, ⨆ x : S, (‖f.1 x‖₊ : ℝ≥0∞) := by rfl

/-- Real supremum bound `(eSupBound ℱ).toReal` (`κ(ℱ)`) of a family `ℱ` of real-valued
functions. -/
def supBound (ℱ : Set (S → ℝ)) : ℝ :=
  (eSupBound ℱ).toReal

theorem supBound_def (ℱ : Set (S → ℝ)) :
    supBound ℱ = (eSupBound ℱ).toReal := by rfl

/-- A family `ℱ` of real-valued functions is universally bounded when `eSupBound ℱ < ⊤`. -/
def IsUniversallyBounded (ℱ : Set (S → ℝ)) : Prop :=
  eSupBound ℱ < ⊤

theorem isUniversallyBounded_def (ℱ : Set (S → ℝ)) :
    IsUniversallyBounded ℱ ↔ eSupBound ℱ < ⊤ := by rfl

@[simp]
theorem supBound_nonneg (ℱ : Set (S → ℝ)) : 0 ≤ supBound ℱ :=
  ENNReal.toReal_nonneg

/-- Pointwise bound `|f x| ≤ supBound ℱ` for any member `f ∈ ℱ` of a universally bounded family. -/
theorem abs_le_supBound {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    {f : S → ℝ} (hf : f ∈ ℱ) (x : S) : |f x| ≤ supBound ℱ := by
  have hle : (‖f x‖₊ : ℝ≥0∞) ≤ eSupBound ℱ :=
    le_iSup_of_le ⟨f, hf⟩ (le_iSup (fun y : S ↦ (‖f y‖₊ : ℝ≥0∞)) x)
  have hreal := ENNReal.toReal_mono hℱ.ne hle
  simpa only [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs, supBound] using hreal

@[simp, grind =]
theorem isUniversallyBounded_iff {ℱ : Set (S → ℝ)} :
    IsUniversallyBounded ℱ ↔ ∃ M ≥ 0, ∀ f ∈ ℱ, ∀ x : S, |f x| ≤ M := by
  constructor
  · intro hℱ
    exact ⟨supBound ℱ, supBound_nonneg ℱ, fun f hf x ↦ abs_le_supBound hℱ hf x⟩
  · rintro ⟨M, hM, hbound⟩
    rw [IsUniversallyBounded, eSupBound]
    refine lt_of_le_of_lt (iSup_le fun f ↦ iSup_le fun x ↦ ?_)
      (ENNReal.coe_lt_top (r := ⟨M, hM⟩))
    exact ENNReal.coe_le_coe.mpr
      (Subtype.mk_le_mk.mpr (by simpa [Real.norm_eq_abs] using hbound f.1 f.2 x))

/-- Monotonicity of `IsUniversallyBounded` under set inclusion. -/
theorem IsUniversallyBounded.mono {ℱ₁ ℱ₂ : Set (S → ℝ)} (hsub : ℱ₁ ⊆ ℱ₂)
    (h₂ : IsUniversallyBounded ℱ₂) : IsUniversallyBounded ℱ₁ := by
  rw [isUniversallyBounded_iff] at h₂ ⊢
  obtain ⟨M, hM, hbound⟩ := h₂
  exact ⟨M, hM, fun f hf x ↦ hbound f (hsub hf) x⟩

end UniversalBoundedness

section IPM

variable {S : Type*} [MeasurableSpace S]

/-- Integral probability metric seminorm `‖ν‖_ℱ = sup ({0} ∪ {|∫ f dν| : f ∈ ℱ})` of a signed
measure `ν` over a test function family `ℱ`. -/
def signedMeasureIPMSeminorm (ℱ : Set (S → ℝ)) (ν : SignedMeasure S) : ℝ :=
  sSup (insert 0 ((fun f ↦ |∫ᵛ x, f x ∂<•ν|) '' ℱ))

theorem signedMeasureIPMSeminorm_def (ℱ : Set (S → ℝ)) (ν : SignedMeasure S) :
    signedMeasureIPMSeminorm ℱ ν = sSup (insert 0 ((fun f ↦ |∫ᵛ x, f x ∂<•ν|) '' ℱ)) := by rfl

/-- Integral probability metric distance `‖μ - η‖_ℱ = sup ({0} ∪ {|∫ f dμ - ∫ f dη| : f ∈ ℱ})`
between two measures `μ` and `η` over a test function family `ℱ`. -/
def ipmDist (ℱ : Set (S → ℝ)) (μ η : Measure S) : ℝ :=
  sSup (insert 0 ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂η|) '' ℱ))

theorem ipmDist_def (ℱ : Set (S → ℝ)) (μ η : Measure S) :
    ipmDist ℱ μ η = sSup (insert 0 ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂η|) '' ℱ)) := by rfl

@[simp]
theorem signedMeasureIPMSeminorm_nonneg (ℱ : Set (S → ℝ)) (ν : SignedMeasure S) :
    0 ≤ signedMeasureIPMSeminorm ℱ ν := by
  by_cases hbdd : BddAbove (insert 0 ((fun f ↦ |∫ᵛ x, f x ∂<•ν|) '' ℱ))
  · exact le_csSup hbdd (mem_insert 0 _)
  · simp [signedMeasureIPMSeminorm, Real.sSup_def, hbdd]

@[simp]
theorem signedMeasureIPMSeminorm_zero (ℱ : Set (S → ℝ)) :
    signedMeasureIPMSeminorm ℱ 0 = 0 := by
  have hsub : insert (0 : ℝ) ((fun f ↦ |∫ᵛ x, f x ∂<•(0 : SignedMeasure S)|) '' ℱ) = {0} := by
    ext r
    simp only [mem_insert_iff, mem_image, VectorMeasure.integral_zero_vectorMeasure, abs_zero,
      mem_singleton_iff, or_iff_left_iff_imp, forall_exists_index, and_imp]
    rintro _ _ rfl
    rfl
  rw [signedMeasureIPMSeminorm, hsub, csSup_singleton]

@[simp]
theorem ipmDist_nonneg (ℱ : Set (S → ℝ)) (μ η : Measure S) :
    0 ≤ ipmDist ℱ μ η := by
  by_cases hbdd : BddAbove (insert 0 ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂η|) '' ℱ))
  · exact le_csSup hbdd (mem_insert 0 _)
  · simp [ipmDist, Real.sSup_def, hbdd]

@[simp]
theorem ipmDist_self (ℱ : Set (S → ℝ)) (μ : Measure S) :
    ipmDist ℱ μ μ = 0 := by
  have hsub : insert (0 : ℝ) ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂μ|) '' ℱ) = {0} := by
    ext r
    simp only [mem_insert_iff, mem_image, sub_self, abs_zero, mem_singleton_iff,
      or_iff_left_iff_imp, forall_exists_index, and_imp]
    rintro _ _ rfl
    rfl
  rw [ipmDist, hsub, csSup_singleton]

/-- Symmetry of `ipmDist` in its two measure arguments. -/
theorem ipmDist_comm (ℱ : Set (S → ℝ)) (μ η : Measure S) :
    ipmDist ℱ μ η = ipmDist ℱ η μ := by
  simp only [ipmDist, abs_sub_comm]

/-- Upper bound criterion for `ipmDist` requiring only `0 ≤ C` and pointwise test bounds. -/
theorem ipmDist_le_of_forall_le {ℱ : Set (S → ℝ)} {μ η : Measure S} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f ∈ ℱ, |∫ x, f x ∂μ - ∫ x, f x ∂η| ≤ C) :
    ipmDist ℱ μ η ≤ C := by
  refine csSup_le (insert_nonempty 0 _) ?_
  rintro r (rfl | ⟨f, hf, rfl⟩)
  · exact hC
  · exact h f hf

private lemma abs_integral_le_supBound_mul_univ {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    (μ : Measure S) [IsFiniteMeasure μ] {f : S → ℝ} (hf : f ∈ ℱ) :
    |∫ x, f x ∂μ| ≤ supBound ℱ * μ.real univ := by
  have hnorm : ∀ x, ‖f x‖ ≤ supBound ℱ := fun x ↦ by
    rw [Real.norm_eq_abs]
    exact abs_le_supBound hℱ hf x
  simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const (ae_of_all μ hnorm)

private lemma bddAbove_insert_abs_integral_sub {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    (μ η : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    BddAbove (insert (0 : ℝ) ((fun f ↦ |∫ x, f x ∂μ - ∫ x, f x ∂η|) '' ℱ)) := by
  refine ⟨supBound ℱ * (μ.real univ + η.real univ), ?_⟩
  rintro r (rfl | ⟨f, hf, rfl⟩)
  · exact mul_nonneg (supBound_nonneg ℱ) (add_nonneg measureReal_nonneg measureReal_nonneg)
  · calc |∫ x, f x ∂μ - ∫ x, f x ∂η|
        ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂η| := abs_sub _ _
      _ ≤ supBound ℱ * μ.real univ + supBound ℱ * η.real univ :=
          add_le_add (abs_integral_le_supBound_mul_univ hℱ μ hf)
            (abs_integral_le_supBound_mul_univ hℱ η hf)
      _ = supBound ℱ * (μ.real univ + η.real univ) := by ring

/-- Every test function in a universally bounded family `ℱ` has integral difference bounded by
`ipmDist ℱ μ η` for finite measures `μ` and `η`. -/
theorem abs_integral_sub_le_ipmDist {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    {μ η : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure η] {f : S → ℝ} (hf : f ∈ ℱ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂η| ≤ ipmDist ℱ μ η :=
  le_csSup (bddAbove_insert_abs_integral_sub hℱ μ η) (mem_insert_of_mem 0 ⟨f, hf, rfl⟩)

/-- Characterization of upper bounds `ipmDist ℱ μ η ≤ C` (with `0 ≤ C`) for finite measures and a
universally bounded family `ℱ`. -/
@[grind =]
theorem ipmDist_le_iff {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    {μ η : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure η] {C : ℝ} (hC : 0 ≤ C) :
    ipmDist ℱ μ η ≤ C ↔ ∀ f ∈ ℱ, |∫ x, f x ∂μ - ∫ x, f x ∂η| ≤ C :=
  ⟨fun h _ hf ↦ (abs_integral_sub_le_ipmDist hℱ hf).trans h, ipmDist_le_of_forall_le hC⟩

/-- For probability measures `μ` and `η` and a universally bounded family `ℱ`,
`ipmDist ℱ μ η ≤ 2 * supBound ℱ`. -/
theorem ipmDist_le_two_mul_supBound {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    (μ η : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    ipmDist ℱ μ η ≤ 2 * supBound ℱ := by
  refine ipmDist_le_of_forall_le (mul_nonneg zero_le_two (supBound_nonneg ℱ)) fun f hf ↦ ?_
  calc |∫ x, f x ∂μ - ∫ x, f x ∂η|
      ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂η| := abs_sub _ _
    _ ≤ supBound ℱ * μ.real univ + supBound ℱ * η.real univ :=
        add_le_add (abs_integral_le_supBound_mul_univ hℱ μ hf)
          (abs_integral_le_supBound_mul_univ hℱ η hf)
    _ = 2 * supBound ℱ := by simp [two_mul]

/-- Triangle inequality for `ipmDist` on finite measures under universal boundedness. -/
theorem ipmDist_triangle {ℱ : Set (S → ℝ)} (hℱ : IsUniversallyBounded ℱ)
    (μ ν η : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    ipmDist ℱ μ η ≤ ipmDist ℱ μ ν + ipmDist ℱ ν η := by
  refine ipmDist_le_of_forall_le (add_nonneg (ipmDist_nonneg _ _ _) (ipmDist_nonneg _ _ _))
    fun f hf ↦ ?_
  calc |∫ x, f x ∂μ - ∫ x, f x ∂η|
      = |(∫ x, f x ∂μ - ∫ x, f x ∂ν) + (∫ x, f x ∂ν - ∫ x, f x ∂η)| := by ring_nf
    _ ≤ |∫ x, f x ∂μ - ∫ x, f x ∂ν| + |∫ x, f x ∂ν - ∫ x, f x ∂η| := abs_add_le _ _
    _ ≤ ipmDist ℱ μ ν + ipmDist ℱ ν η :=
        add_le_add (abs_integral_sub_le_ipmDist hℱ hf) (abs_integral_sub_le_ipmDist hℱ hf)

private lemma integrable_of_mem_universallyBounded {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (μ : Measure S) [IsFiniteMeasure μ] {f : S → ℝ} (hf : f ∈ ℱ) :
    Integrable f μ :=
  Integrable.of_bound (hℱ_meas f hf).aestronglyMeasurable (supBound ℱ)
    (ae_of_all μ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_le_supBound hℱ_bdd hf x)

/-- The signed-measure IPM seminorm of `μ.toSignedMeasure - η.toSignedMeasure` coincides with
`ipmDist ℱ μ η` whenever all functions in `ℱ` are integrable against both finite measures. -/
theorem signedMeasureIPMSeminorm_sub_eq_ipmDist_of_integrable {ℱ : Set (S → ℝ)}
    {μ η : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure η]
    (hℱ : ∀ f ∈ ℱ, Integrable f μ ∧ Integrable f η) :
    signedMeasureIPMSeminorm ℱ (μ.toSignedMeasure - η.toSignedMeasure) = ipmDist ℱ μ η := by
  rw [signedMeasureIPMSeminorm, ipmDist]
  congr 2
  refine image_congr fun f hf ↦ ?_
  obtain ⟨hfμ, hfη⟩ := hℱ f hf
  have hμv : μ.toSignedMeasure.Integrable f := by
    simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hfμ
  have hηv : η.toSignedMeasure.Integrable f := by
    simpa [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hfη
  rw [VectorMeasure.integral_sub_vectorMeasure hμv hηv, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.integral_toSignedMeasure]

/-- For finite measures `μ` and `η` and a universally bounded family `ℱ` of measurable functions,
`signedMeasureIPMSeminorm ℱ (μ.toSignedMeasure - η.toSignedMeasure) = ipmDist ℱ μ η`. -/
theorem signedMeasureIPMSeminorm_sub_eq_ipmDist {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    {μ η : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    signedMeasureIPMSeminorm ℱ (μ.toSignedMeasure - η.toSignedMeasure) = ipmDist ℱ μ η :=
  signedMeasureIPMSeminorm_sub_eq_ipmDist_of_integrable fun _ hf ↦
    ⟨integrable_of_mem_universallyBounded hℱ_meas hℱ_bdd μ hf,
      integrable_of_mem_universallyBounded hℱ_meas hℱ_bdd η hf⟩

/-- Concrete witness that `ipmDist ℱ` (and hence `signedMeasureIPMSeminorm ℱ`) is only a seminorm
and not a norm in general: on `Bool`, the nonempty universally bounded measurable family `{1}`
cannot distinguish `Measure.dirac true` from `Measure.dirac false`. -/
theorem exists_ne_and_ipmDist_eq_zero :
    ∃ (ℱ : Set (Bool → ℝ)) (μ η : Measure Bool)
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure η),
      ℱ.Nonempty ∧ (∀ f ∈ ℱ, Measurable f) ∧ IsUniversallyBounded ℱ ∧ μ ≠ η ∧
        ipmDist ℱ μ η = 0 ∧
        μ.toSignedMeasure - η.toSignedMeasure ≠ 0 ∧
        signedMeasureIPMSeminorm ℱ (μ.toSignedMeasure - η.toSignedMeasure) = 0 := by
  let ℱ₀ : Set (Bool → ℝ) := {fun _ ↦ 1}
  have hmeas : ∀ f ∈ ℱ₀, Measurable f := by rintro f rfl; exact measurable_const
  have hbdd : IsUniversallyBounded ℱ₀ := isUniversallyBounded_iff.mpr
    ⟨1, zero_le_one, fun f hf _ ↦ by rw [mem_singleton_iff.mp hf]; norm_num⟩
  have hipm : ipmDist ℱ₀ (Measure.dirac true) (Measure.dirac false) = 0 := by
    refine le_antisymm (ipmDist_le_of_forall_le le_rfl ?_) (ipmDist_nonneg _ _ _)
    rintro f rfl; simp
  refine ⟨ℱ₀, Measure.dirac true, Measure.dirac false, inferInstance, inferInstance,
    singleton_nonempty _, hmeas, hbdd, ?_, hipm, ?_, ?_⟩
  · intro hEq
    have htrue := congrArg (fun ν : Measure Bool ↦ ν {true}) hEq
    simp at htrue
  · intro hsub
    have htrue := congrArg (fun ν : SignedMeasure Bool ↦ ν {true}) hsub
    simp [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton true)] at htrue
  · rw [signedMeasureIPMSeminorm_sub_eq_ipmDist hmeas hbdd, hipm]

/-- The `w`-weighted family `ℱ_w = {f : S → ℝ | Measurable f ∧ ∀ x, |f x| ≤ w x}`. -/
def weightedBoundedSet (w : S → ℝ) : Set (S → ℝ) :=
  {f : S → ℝ | Measurable f ∧ ∀ x, |f x| ≤ w x}

theorem weightedBoundedSet_def (w : S → ℝ) :
    weightedBoundedSet w = {f : S → ℝ | Measurable f ∧ ∀ x, |f x| ≤ w x} := by rfl

/-- The unit-bounded measurable family `ℱ_e = {f : S → ℝ | Measurable f ∧ ∀ x, |f x| ≤ 1}`. -/
def unitBoundedSet : Set (S → ℝ) :=
  weightedBoundedSet (fun _ : S ↦ 1)

theorem unitBoundedSet_def :
    (unitBoundedSet : Set (S → ℝ)) = weightedBoundedSet (fun _ : S ↦ 1) := by rfl

/-- The `w`-weighted IPM `‖μ - η‖_w = ipmDist (weightedBoundedSet w) μ η`. -/
def weightedIPM (w : S → ℝ) (μ η : Measure S) : ℝ :=
  ipmDist (weightedBoundedSet w) μ η

theorem weightedIPM_def (w : S → ℝ) :
    weightedIPM w = ipmDist (weightedBoundedSet w) := by rfl

@[simp, grind =]
theorem weightedIPM_apply (w : S → ℝ) (μ η : Measure S) :
    weightedIPM w μ η = ipmDist (weightedBoundedSet w) μ η := by rfl

@[simp, grind =]
theorem mem_weightedBoundedSet_iff {w f : S → ℝ} :
    f ∈ weightedBoundedSet w ↔ Measurable f ∧ ∀ x, |f x| ≤ w x := by rfl

@[simp, grind =]
theorem mem_unitBoundedSet_iff {f : S → ℝ} :
    f ∈ unitBoundedSet ↔ Measurable f ∧ ∀ x, |f x| ≤ 1 := by rfl

/-- Every function in `unitBoundedSet` is measurable. -/
theorem measurable_of_mem_unitBoundedSet {f : S → ℝ} (hf : f ∈ unitBoundedSet) :
    Measurable f := hf.1

/-- The unit-bounded family `unitBoundedSet` is universally bounded. -/
theorem isUniversallyBounded_unitBoundedSet :
    IsUniversallyBounded (unitBoundedSet (S := S)) := by
  rw [isUniversallyBounded_iff]
  exact ⟨1, zero_le_one, fun _ hf x ↦ hf.2 x⟩

/-- The supremum bound `supBound unitBoundedSet` is at most `1`. -/
theorem supBound_unitBoundedSet_le_one :
    supBound (unitBoundedSet (S := S)) ≤ 1 := by
  rw [supBound]
  have hle : eSupBound (unitBoundedSet (S := S)) ≤ 1 := by
    refine iSup_le fun f ↦ iSup_le fun x ↦ ?_
    exact ENNReal.coe_le_one_iff.mpr
      (Subtype.mk_le_mk.mpr (by simpa [Real.norm_eq_abs] using f.2.2 x))
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle

end IPM

section LipschitzSets

variable {S : Type*} [PseudoMetricSpace S]

/-- The family `Lip(r)` of functions `f : S → ℝ` satisfying `|f x - f y| ≤ r * dist x y` for all
`x, y : S`. -/
def lipSet (r : ℝ) : Set (S → ℝ) :=
  {f : S → ℝ | ∀ x y : S, |f x - f y| ≤ r * dist x y}

theorem lipSet_def (r : ℝ) :
    lipSet (S := S) r = {f : S → ℝ | ∀ x y : S, |f x - f y| ≤ r * dist x y} := by rfl

/-- The family `Lip_b(r)` of functions `f : S → ℝ` bounded by `1` in absolute value and satisfying
`|f x - f y| ≤ r * dist x y` for all `x, y : S`. -/
def lipBoundedSet (r : ℝ) : Set (S → ℝ) :=
  {f : S → ℝ | (∀ x : S, |f x| ≤ 1) ∧ ∀ x y : S, |f x - f y| ≤ r * dist x y}

theorem lipBoundedSet_def (r : ℝ) :
    lipBoundedSet (S := S) r =
      {f : S → ℝ | (∀ x : S, |f x| ≤ 1) ∧ ∀ x y : S, |f x - f y| ≤ r * dist x y} := by rfl

@[simp, grind =]
theorem mem_lipSet_iff {r : ℝ} {f : S → ℝ} :
    f ∈ lipSet r ↔ ∀ x y : S, |f x - f y| ≤ r * dist x y := by rfl

@[simp, grind =]
theorem mem_lipBoundedSet_iff {r : ℝ} {f : S → ℝ} :
    f ∈ lipBoundedSet r ↔
      (∀ x : S, |f x| ≤ 1) ∧ ∀ x y : S, |f x - f y| ≤ r * dist x y := by rfl

/-- Monotonicity of `lipSet r` in the Lipschitz parameter `r`. -/
theorem lipSet_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    lipSet (S := S) r₁ ⊆ lipSet r₂ :=
  fun _ hf x y ↦ (hf x y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)

/-- Monotonicity of `lipBoundedSet r` in the Lipschitz parameter `r`. -/
theorem lipBoundedSet_mono {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    lipBoundedSet (S := S) r₁ ⊆ lipBoundedSet r₂ :=
  fun _ hf ↦ ⟨hf.1, lipSet_mono h hf.2⟩

/-- The family `lipBoundedSet r` is universally bounded for every `r : ℝ`. -/
theorem isUniversallyBounded_lipBoundedSet (r : ℝ) :
    IsUniversallyBounded (lipBoundedSet (S := S) r) := by
  rw [isUniversallyBounded_iff]
  exact ⟨1, zero_le_one, fun _ hf x ↦ hf.1 x⟩

/-- For `0 ≤ r`, membership in `lipSet r` gives `LipschitzWith ⟨r, hr⟩ f`. -/
theorem lipschitzWith_of_mem_lipSet {r : ℝ} (hr : 0 ≤ r) {f : S → ℝ} (hf : f ∈ lipSet r) :
    LipschitzWith ⟨r, hr⟩ f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq]
    exact hf x y

/-- Every function in `lipSet r` is continuous, unconditionally in `r : ℝ`. -/
theorem continuous_of_mem_lipSet {r : ℝ} {f : S → ℝ} (hf : f ∈ lipSet r) :
    Continuous f :=
  (lipschitzWith_of_mem_lipSet (le_max_right r 0) (lipSet_mono (le_max_left r 0) hf)).continuous

/-- On a pseudometric space with measurable open sets, every `f ∈ lipBoundedSet r` is measurable. -/
theorem measurable_of_mem_lipBoundedSet [MeasurableSpace S] [OpensMeasurableSpace S]
    {r : ℝ} {f : S → ℝ} (hf : f ∈ lipBoundedSet r) :
    Measurable f :=
  (continuous_of_mem_lipSet hf.2).measurable

end LipschitzSets

/-! ### 2. Total-Variation Duality, Transition Operator, and Function Inclusion -/

section TVAndKernelInclusion

variable {S : Type*} [MeasurableSpace S]

private lemma abs_integral_sub_le_of_le_measure {ν₁ ν₂ : Measure S} [IsFiniteMeasure ν₂]
    (hle : ν₁ ≤ ν₂) {f : S → ℝ} (hf_meas : Measurable f) (hf_bdd : ∀ x, |f x| ≤ 1) :
    |∫ x, f x ∂ν₁ - ∫ x, f x ∂ν₂| ≤ ν₂.real univ - ν₁.real univ := by
  have hfin₁ : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le ν₂ hle
  have hf₂ : Integrable f ν₂ :=
    Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (ae_of_all ν₂ fun x ↦ by rw [Real.norm_eq_abs]; exact hf_bdd x)
  have hf₁ : Integrable f ν₁ := hf₂.mono_measure hle
  have hc₁ : Integrable (fun _ : S ↦ (1 : ℝ)) ν₁ := integrable_const 1
  have hc₂ : Integrable (fun _ : S ↦ (1 : ℝ)) ν₂ := integrable_const 1
  have hpos_le : ∫ x, (1 + f x) ∂ν₁ ≤ ∫ x, (1 + f x) ∂ν₂ :=
    integral_mono_measure hle
      (ae_of_all ν₂ fun x ↦ by change 0 ≤ 1 + f x; linarith [(abs_le.mp (hf_bdd x)).1])
      (hc₂.add hf₂)
  have hneg_le : ∫ x, (1 - f x) ∂ν₁ ≤ ∫ x, (1 - f x) ∂ν₂ :=
    integral_mono_measure hle
      (ae_of_all ν₂ fun x ↦ by change 0 ≤ 1 - f x; linarith [(abs_le.mp (hf_bdd x)).2])
      (hc₂.sub hf₂)
  rw [integral_add hc₁ hf₁, integral_add hc₂ hf₂] at hpos_le
  rw [integral_sub hc₁ hf₁, integral_sub hc₂ hf₂] at hneg_le
  simp only [integral_const, smul_eq_mul, mul_one] at hpos_le hneg_le
  rw [abs_le]
  constructor <;> linarith

/-- The IPM distance over `unitBoundedSet` between finite measures coincides with Mathlib's total
variation distance `tvDist μ η`. -/
theorem ipmDist_unitBoundedSet_eq_tvDist (μ η : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    ipmDist unitBoundedSet μ η = tvDist μ η := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ η
  refine le_antisymm ?_ ?_
  · refine ipmDist_le_of_forall_le tvDist_nonneg fun f hf ↦ ?_
    have hfμ : Integrable f μ :=
      integrable_of_mem_universallyBounded (fun _ ↦ measurable_of_mem_unitBoundedSet)
        isUniversallyBounded_unitBoundedSet μ hf
    have hfη : Integrable f η :=
      integrable_of_mem_universallyBounded (fun _ ↦ measurable_of_mem_unitBoundedSet)
        isUniversallyBounded_unitBoundedSet η hf
    rw [← integral_add_compl hs.measurableSet hfμ, ← integral_add_compl hs.measurableSet hfη]
    have h_on_s := abs_integral_sub_le_of_le_measure hs.le_on hf.1 hf.2
    have h_on_sc := abs_integral_sub_le_of_le_measure hs.ge_on_compl hf.1 hf.2
    simp only [Measure.real, Measure.restrict_apply_univ] at h_on_s h_on_sc
    calc |(∫ x in s, f x ∂μ + ∫ x in sᶜ, f x ∂μ) - (∫ x in s, f x ∂η + ∫ x in sᶜ, f x ∂η)|
        = |(∫ x in s, f x ∂μ - ∫ x in s, f x ∂η) +
            (∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂η)| := by ring_nf
      _ ≤ |∫ x in s, f x ∂μ - ∫ x in s, f x ∂η| +
            |∫ x in sᶜ, f x ∂μ - ∫ x in sᶜ, f x ∂η| := abs_add_le _ _
      _ = |∫ x in s, f x ∂μ - ∫ x in s, f x ∂η| +
            |∫ x in sᶜ, f x ∂η - ∫ x in sᶜ, f x ∂μ| := by rw [abs_sub_comm _ (∫ x in sᶜ, f x ∂μ)]
      _ ≤ (η.real s - μ.real s) + (μ.real sᶜ - η.real sᶜ) := add_le_add h_on_s h_on_sc
      _ = tvDist μ η := hs.tvDist_eq.symm
  · let g : S → ℝ := sᶜ.indicator 1 - s.indicator 1
    have hg_mem : g ∈ unitBoundedSet := by
      refine ⟨(measurable_const.indicator hs.measurableSet.compl).sub
        (measurable_const.indicator hs.measurableSet), fun x ↦ ?_⟩
      by_cases hx : x ∈ s <;> simp [g, hx]
    have hg_int : ∀ (ν : Measure S) [IsFiniteMeasure ν], ∫ x, g x ∂ν = ν.real sᶜ - ν.real s :=
      fun ν _ ↦ by
        change ∫ x, (sᶜ.indicator (fun _ : S ↦ (1 : ℝ)) x -
          s.indicator (fun _ : S ↦ (1 : ℝ)) x) ∂ν = _
        rw [integral_sub ((integrable_const (1 : ℝ)).indicator hs.measurableSet.compl)
          ((integrable_const (1 : ℝ)).indicator hs.measurableSet),
          integral_indicator_const (1 : ℝ) hs.measurableSet.compl,
          integral_indicator_const (1 : ℝ) hs.measurableSet]
        simp [smul_eq_mul]
    have hdiff : ∫ x, g x ∂μ - ∫ x, g x ∂η = tvDist μ η := by
      rw [hg_int μ, hg_int η, hs.tvDist_eq]; ring
    calc tvDist μ η
        = |tvDist μ η| := (abs_of_nonneg tvDist_nonneg).symm
      _ = |∫ x, g x ∂μ - ∫ x, g x ∂η| := by rw [hdiff]
      _ ≤ ipmDist unitBoundedSet μ η :=
          abs_integral_sub_le_ipmDist isUniversallyBounded_unitBoundedSet hg_mem

/-- The unit-weighted IPM `weightedIPM (fun _ ↦ 1) μ η` between finite measures equals the total
variation distance `tvDist μ η`. -/
theorem weightedIPM_one_eq_tvDist (μ η : Measure S)
    [IsFiniteMeasure μ] [IsFiniteMeasure η] :
    weightedIPM (fun _ : S ↦ 1) μ η = tvDist μ η :=
  ipmDist_unitBoundedSet_eq_tvDist μ η

/-- For probability measures `μ` and `η`, the total variation distance `tvDist μ η` is at most
`2`. -/
theorem tvDist_le_two_of_isProbabilityMeasure (μ η : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η] :
    tvDist μ η ≤ 2 := by
  rw [← ipmDist_unitBoundedSet_eq_tvDist]
  exact (ipmDist_le_two_mul_supBound isUniversallyBounded_unitBoundedSet μ η).trans
    (by linarith [supBound_unitBoundedSet_le_one (S := S)])

/-- Convergence of a sequence of measures `η n` to `η_inf` in total variation distance. -/
def TendstoInTV (η : ℕ → Measure S) (η_inf : Measure S) : Prop :=
  Tendsto (fun n ↦ tvDist (η n) η_inf) atTop (𝓝 0)

theorem tendstoInTV_def (η : ℕ → Measure S) (η_inf : Measure S) :
    TendstoInTV η η_inf ↔ Tendsto (fun n ↦ tvDist (η n) η_inf) atTop (𝓝 0) := by rfl

@[simp, grind =]
theorem tendstoInTV_iff {η : ℕ → Measure S} {η_inf : Measure S} :
    TendstoInTV η η_inf ↔ Tendsto (fun n ↦ tvDist (η n) η_inf) atTop (𝓝 0) := by rfl

/-- For finite measures, total-variation convergence `TendstoInTV` is equivalent to convergence in
`ipmDist unitBoundedSet`. -/
theorem tendstoInTV_iff_ipmDist_unitBoundedSet (η : ℕ → Measure S) [∀ n, IsFiniteMeasure (η n)]
    (η_inf : Measure S) [IsFiniteMeasure η_inf] :
    TendstoInTV η η_inf ↔ Tendsto (fun n ↦ ipmDist unitBoundedSet (η n) η_inf) atTop (𝓝 0) := by
  simp_rw [tendstoInTV_iff, ipmDist_unitBoundedSet_eq_tvDist]

/-- Markov transition expectation operator `(Q f)(x) = ∫ y, f y ∂(Q x)`. -/
def kernelObsOp (Q : Kernel S S) (f : S → ℝ) (x : S) : ℝ :=
  ∫ y, f y ∂(Q x)

theorem kernelObsOp_def (Q : Kernel S S) (f : S → ℝ) :
    kernelObsOp Q f = fun x ↦ ∫ y, f y ∂(Q x) := by rfl

@[simp, grind =]
theorem kernelObsOp_apply (Q : Kernel S S) (f : S → ℝ) (x : S) :
    kernelObsOp Q f x = ∫ y, f y ∂(Q x) := by rfl

/-- A transition kernel `Q` has the `ℱ`-inclusion property when `f ∈ ℱ` implies
`kernelObsOp Q f ∈ ℱ`. -/
def HasFunctionInclusion (Q : Kernel S S) (ℱ : Set (S → ℝ)) : Prop :=
  ∀ ⦃f : S → ℝ⦄, f ∈ ℱ → kernelObsOp Q f ∈ ℱ

theorem hasFunctionInclusion_def (Q : Kernel S S) (ℱ : Set (S → ℝ)) :
    HasFunctionInclusion Q ℱ ↔ ∀ ⦃f : S → ℝ⦄, f ∈ ℱ → kernelObsOp Q f ∈ ℱ := by rfl

@[simp, grind =]
theorem hasFunctionInclusion_iff {Q : Kernel S S} {ℱ : Set (S → ℝ)} :
    HasFunctionInclusion Q ℱ ↔ ∀ ⦃f : S → ℝ⦄, f ∈ ℱ → kernelObsOp Q f ∈ ℱ := by rfl

/-- Every Markov kernel preserves the unit-bounded measurable family `unitBoundedSet`. -/
theorem hasFunctionInclusion_unitBoundedSet (Q : Kernel S S) [IsMarkovKernel Q] :
    HasFunctionInclusion Q unitBoundedSet := by
  intro f hf
  refine ⟨hf.1.stronglyMeasurable.integral_kernel.measurable, fun x ↦ ?_⟩
  have hnorm : ∀ y, ‖f y‖ ≤ 1 := fun y ↦ by rw [Real.norm_eq_abs]; exact hf.2 y
  have hle := norm_integral_le_of_norm_le_const (ae_of_all (Q x) hnorm)
  rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hle
  exact hle

/-- The time-`m` marginal of the canonical path-space law `markovChainLaw (Measure.dirac x) Q`
equals the `m`-step kernel distribution `(Q ^ m) x`. -/
theorem markovChainLaw_dirac_map_eval (Q : Kernel S S) [IsMarkovKernel Q] (x : S) (m : ℕ) :
    (markovChainLaw (Measure.dirac x) Q).map (fun ω ↦ ω m) = (Q ^ m) x := by
  have h := congrArg (fun κ : Kernel S S ↦ κ x) (Q.markovChainKernel_map_eval m)
  simpa only [Kernel.map_apply _ (measurable_pi_apply m), Kernel.markovChainKernel_apply] using h

private lemma integral_pow_succ_eq_integral_kernelObsOp (Q : Kernel S S) [IsMarkovKernel Q]
    {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (x : S) (m : ℕ) :
    ∫ z, f z ∂((Q ^ (m + 1)) x) = ∫ y, kernelObsOp Q f y ∂((Q ^ m) x) := by
  have hpow : (Q ^ (m + 1) : Kernel S S) = Q ∘ₖ (Q ^ m) := by
    rw [Nat.add_comm m 1, Kernel.pow_add, pow_one]
  have hf_int : Integrable f ((Q ∘ₖ (Q ^ m)) x) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf_bdd z)
  rw [hpow, Kernel.integral_comp hf_int]
  rfl

private lemma integral_invariant_eq_integral_kernelObsOp (Q : Kernel S S)
    {π : Measure S} [IsFiniteMeasure π] (hπ : Q.Invariant π)
    {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) :
    ∫ z, f z ∂π = ∫ y, kernelObsOp Q f y ∂π := by
  have hcomp : π = (Q ∘ₖ Kernel.const Unit π) () := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact hπ.def.symm
  have hf_int : Integrable f ((Q ∘ₖ Kernel.const Unit π) ()) := by
    rw [← hcomp]
    exact Integrable.of_bound hf_meas.aestronglyMeasurable M
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf_bdd z)
  calc ∫ z, f z ∂π
      = ∫ z, f z ∂(Q ∘ₖ Kernel.const Unit π) () := by rw [← hcomp]
    _ = ∫ y, (∫ z, f z ∂Q y) ∂(Kernel.const Unit π ()) := Kernel.integral_comp hf_int
    _ = ∫ y, kernelObsOp Q f y ∂π := by simp only [Kernel.const_apply, kernelObsOp_apply]

/-- One-step contraction of equilibrium IPM distance along powers of a Markov kernel preserving a
universally bounded measurable test family `ℱ`. -/
theorem ipmDist_pow_succ_invariant_le {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (Q : Kernel S S) [IsMarkovKernel Q] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : Q.Invariant π) (hinc : HasFunctionInclusion Q ℱ) (x : S) (m : ℕ) :
    ipmDist ℱ ((Q ^ (m + 1)) x) π ≤ ipmDist ℱ ((Q ^ m) x) π := by
  refine ipmDist_le_of_forall_le (ipmDist_nonneg _ _ _) fun f hf ↦ ?_
  rw [integral_pow_succ_eq_integral_kernelObsOp Q (hℱ_meas f hf) (abs_le_supBound hℱ_bdd hf) x m,
    integral_invariant_eq_integral_kernelObsOp Q hπ (hℱ_meas f hf) (abs_le_supBound hℱ_bdd hf)]
  exact abs_integral_sub_le_ipmDist hℱ_bdd (hinc hf)

/-- The sequence `m ↦ ipmDist ℱ ((Q ^ m) x) π` is non-increasing whenever `π` is `Q`-invariant and
`Q` preserves the universally bounded measurable family `ℱ`. -/
theorem antitone_ipmDist_pow_invariant {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (Q : Kernel S S) [IsMarkovKernel Q] {π : Measure S} [IsProbabilityMeasure π]
    (hπ : Q.Invariant π) (hinc : HasFunctionInclusion Q ℱ) (x : S) :
    Antitone (fun m : ℕ ↦ ipmDist ℱ ((Q ^ m) x) π) :=
  antitone_nat_of_succ_le (ipmDist_pow_succ_invariant_le hℱ_meas hℱ_bdd Q hπ hinc x)

end TVAndKernelInclusion

/-! ### 3. General Strong Interchange, Diagonal Convergence, and Total-Variation Specialization -/

section StrongInterchange

variable {S : Type*} [MeasurableSpace S]

private lemma integrable_kernelObsOp_of_mem {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (Q : Kernel S S) [IsMarkovKernel Q] (μ : Measure S) [IsFiniteMeasure μ]
    {f : S → ℝ} (hf : f ∈ ℱ) :
    Integrable (kernelObsOp Q f) μ :=
  Integrable.of_bound ((hℱ_meas f hf).stronglyMeasurable.integral_kernel.aestronglyMeasurable)
    (supBound ℱ)
    (ae_of_all μ fun x ↦ by
      rw [Real.norm_eq_abs, kernelObsOp_apply]
      have hnorm : ∀ y, ‖f y‖ ≤ supBound ℱ := fun y ↦ by
        rw [Real.norm_eq_abs]
        exact abs_le_supBound hℱ_bdd hf y
      have hle := norm_integral_le_of_norm_le_const (ae_of_all (Q x) hnorm)
      simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
        mul_one] using hle)

private lemma ipmDist_pow_succ_le_lintegral {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (hinc : ∀ n, HasFunctionInclusion (P n) ℱ) (m n : ℕ) (x : S) :
    ipmDist ℱ ((P n ^ (m + 1)) x) ((P_inf ^ (m + 1)) x) ≤
      (∫⁻ y, ENNReal.ofReal (ipmDist ℱ (P n y) (P_inf y)) ∂((P_inf ^ m) x)).toReal +
        ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) := by
  have hbound_top : ∫⁻ y, ENNReal.ofReal (ipmDist ℱ (P n y) (P_inf y)) ∂((P_inf ^ m) x) ≠ ∞ := by
    have hle : (∫⁻ y, ENNReal.ofReal (ipmDist ℱ (P n y) (P_inf y)) ∂((P_inf ^ m) x)) ≤
        ∫⁻ _ : S, ENNReal.ofReal (2 * supBound ℱ) ∂((P_inf ^ m) x) :=
      lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (ipmDist_le_two_mul_supBound hℱ_bdd _ _)
    refine (hle.trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  refine ipmDist_le_of_forall_le
    (add_nonneg ENNReal.toReal_nonneg (ipmDist_nonneg _ _ _)) fun f hf ↦ ?_
  rw [integral_pow_succ_eq_integral_kernelObsOp (P n) (hℱ_meas f hf)
      (abs_le_supBound hℱ_bdd hf) x m,
    integral_pow_succ_eq_integral_kernelObsOp P_inf (hℱ_meas f hf)
      (abs_le_supBound hℱ_bdd hf) x m]
  have hf_pn : Integrable (kernelObsOp (P n) f) ((P_inf ^ m) x) :=
    integrable_kernelObsOp_of_mem hℱ_meas hℱ_bdd (P n) ((P_inf ^ m) x) hf
  have hf_pinf : Integrable (kernelObsOp P_inf f) ((P_inf ^ m) x) :=
    integrable_kernelObsOp_of_mem hℱ_meas hℱ_bdd P_inf ((P_inf ^ m) x) hf
  have hsplit : ∫ y, kernelObsOp (P n) f y ∂((P n ^ m) x) -
      ∫ y, kernelObsOp P_inf f y ∂((P_inf ^ m) x) =
      (∫ y, kernelObsOp (P n) f y ∂((P n ^ m) x) -
        ∫ y, kernelObsOp (P n) f y ∂((P_inf ^ m) x)) +
      (∫ y, (kernelObsOp (P n) f y - kernelObsOp P_inf f y) ∂((P_inf ^ m) x)) := by
    rw [integral_sub hf_pn hf_pinf]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have hnorm : |∫ y, (kernelObsOp (P n) f y - kernelObsOp P_inf f y) ∂((P_inf ^ m) x)| ≤
        (∫⁻ y, ENNReal.ofReal ‖kernelObsOp (P n) f y - kernelObsOp P_inf f y‖
          ∂((P_inf ^ m) x)).toReal := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_lintegral_norm
        (fun y ↦ kernelObsOp (P n) f y - kernelObsOp P_inf f y)
    refine hnorm.trans (ENNReal.toReal_mono hbound_top (lintegral_mono fun y ↦ ?_))
    rw [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (abs_integral_sub_le_ipmDist hℱ_bdd hf)
  · exact abs_integral_sub_le_ipmDist hℱ_bdd (hinc n hf)

private lemma tendsto_toReal_lintegral_ofReal_zero {d : ℕ → S → ℝ} {B : ℝ}
    (hd_bdd : ∀ n y, d n y ≤ B) (hd_lim : ∀ y : S, Tendsto (fun n ↦ d n y) atTop (𝓝 0))
    (μ : Measure S) [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ (∫⁻ y, ENNReal.ofReal (d n y) ∂μ).toReal) atTop (𝓝 0) := by
  let g : ℕ → S → ℝ≥0∞ := fun n y ↦ ENNReal.ofReal (d n y)
  have hlim_enorm : ∀ y, Tendsto (fun n ↦ g n y) atTop (𝓝 0) := fun y ↦ by
    simpa only [g, Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hd_lim y)
  choose h hh_meas hh_le hh_eq using
    fun n ↦ exists_measurable_le_lintegral_eq μ (g n)
  have hh_bound : ∀ n, h n ≤ᵐ[μ] fun _ ↦ ENNReal.ofReal B := fun n ↦
    ae_of_all μ fun y ↦ (hh_le n y).trans (ENNReal.ofReal_le_ofReal (hd_bdd n y))
  have hh_lim : ∀ᵐ y ∂μ, Tendsto (fun n ↦ h n y) atTop (𝓝 0) := ae_of_all μ fun y ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hlim_enorm y)
      (fun _ ↦ zero_le) (fun n ↦ hh_le n y)
  have htend_enorm : Tendsto (fun n ↦ ∫⁻ y, g n y ∂μ) atTop (𝓝 0) := by
    have hB_int : (∫⁻ _ : S, ENNReal.ofReal B ∂μ) ≠ ∞ := by
      rw [lintegral_const]
      exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
    have h_int_lim : Tendsto (fun n ↦ ∫⁻ y, h n y ∂μ) atTop (𝓝 (∫⁻ _ : S, (0 : ℝ≥0∞) ∂μ)) :=
      tendsto_lintegral_of_dominated_convergence (fun _ ↦ ENNReal.ofReal B) hh_meas hh_bound
        hB_int hh_lim
    simpa only [hh_eq, lintegral_zero] using h_int_lim
  simpa only [g, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_enorm

/-- For every fixed time `m : ℕ` and initial state `x : S`, one-step convergence and
`HasFunctionInclusion (P n) ℱ` imply `m`-step convergence
`ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) → 0`. -/
theorem tendsto_ipmDist_pow_of_one_step {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    (hinc : ∀ n, HasFunctionInclusion (P n) ℱ)
    (h1 : ∀ y : S, Tendsto (fun n ↦ ipmDist ℱ (P n y) (P_inf y)) atTop (𝓝 0))
    (m : ℕ) (x : S) :
    Tendsto (fun n ↦ ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x)) atTop (𝓝 0) := by
  induction m with
  | zero =>
    simp only [pow_zero, ipmDist_self]
    exact tendsto_const_nhds
  | succ m ih =>
    have hterm1 : Tendsto
        (fun n ↦ (∫⁻ y, ENNReal.ofReal (ipmDist ℱ (P n y) (P_inf y)) ∂((P_inf ^ m) x)).toReal)
        atTop (𝓝 0) :=
      tendsto_toReal_lintegral_ofReal_zero
        (fun n y ↦ ipmDist_le_two_mul_supBound hℱ_bdd (P n y) (P_inf y)) h1 ((P_inf ^ m) x)
    have hsum : Tendsto (fun n ↦
        (∫⁻ y, ENNReal.ofReal (ipmDist ℱ (P n y) (P_inf y)) ∂((P_inf ^ m) x)).toReal +
          ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x)) atTop (𝓝 (0 + 0)) :=
      hterm1.add ih
    rw [add_zero] at hsum
    exact squeeze_zero (fun n ↦ ipmDist_nonneg _ _ _)
      (fun n ↦ ipmDist_pow_succ_le_lintegral hℱ_meas hℱ_bdd P P_inf hinc m n x) hsum

private lemma ipmDist_pow_le_finset_sup_add {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (hinc : ∀ n, HasFunctionInclusion (P n) ℱ) (hinc_inf : HasFunctionInclusion P_inf ℱ)
    (x : S) (t : ℕ) (hne : (Finset.range (t + 1)).Nonempty) (n m : ℕ) :
    ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) ≤
      2 * ((Finset.range (t + 1)).sup' hne
        (fun j ↦ ipmDist ℱ ((P n ^ j) x) ((P_inf ^ j) x))) +
      2 * ipmDist ℱ (π n) π_inf +
      2 * ipmDist ℱ ((P_inf ^ t) x) π_inf := by
  have hmax_le : ∀ j ≤ t, ipmDist ℱ ((P n ^ j) x) ((P_inf ^ j) x) ≤
      (Finset.range (t + 1)).sup' hne
        (fun i ↦ ipmDist ℱ ((P n ^ i) x) ((P_inf ^ i) x)) := fun j hj ↦
    Finset.le_sup' (fun i ↦ ipmDist ℱ ((P n ^ i) x) ((P_inf ^ i) x))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  by_cases hmt : m ≤ t
  · have h1 := hmax_le m hmt
    have h0a : 0 ≤ (Finset.range (t + 1)).sup' hne
        (fun i ↦ ipmDist ℱ ((P n ^ i) x) ((P_inf ^ i) x)) :=
      (ipmDist_nonneg _ _ _).trans (hmax_le 0 (Nat.zero_le t))
    have h0b : 0 ≤ ipmDist ℱ (π n) π_inf := ipmDist_nonneg _ _ _
    have h0c : 0 ≤ ipmDist ℱ ((P_inf ^ t) x) π_inf := ipmDist_nonneg _ _ _
    linarith
  · have htm : t ≤ m := le_of_not_ge hmt
    have htri1 : ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) ≤
        ipmDist ℱ ((P n ^ m) x) (π n) + ipmDist ℱ (π n) ((P_inf ^ m) x) :=
      ipmDist_triangle hℱ_bdd ((P n ^ m) x) (π n) ((P_inf ^ m) x)
    have htri2 : ipmDist ℱ (π n) ((P_inf ^ m) x) ≤
        ipmDist ℱ (π n) π_inf + ipmDist ℱ π_inf ((P_inf ^ m) x) :=
      ipmDist_triangle hℱ_bdd (π n) π_inf ((P_inf ^ m) x)
    have hanti_n : ipmDist ℱ ((P n ^ m) x) (π n) ≤ ipmDist ℱ ((P n ^ t) x) (π n) :=
      antitone_ipmDist_pow_invariant hℱ_meas hℱ_bdd (P n) (hπ n) (hinc n) x htm
    have hanti_inf : ipmDist ℱ ((P_inf ^ m) x) π_inf ≤ ipmDist ℱ ((P_inf ^ t) x) π_inf :=
      antitone_ipmDist_pow_invariant hℱ_meas hℱ_bdd P_inf hπ_inf hinc_inf x htm
    have htri3 : ipmDist ℱ ((P n ^ t) x) (π n) ≤
        ipmDist ℱ ((P n ^ t) x) ((P_inf ^ t) x) +
          ipmDist ℱ ((P_inf ^ t) x) (π n) :=
      ipmDist_triangle hℱ_bdd ((P n ^ t) x) ((P_inf ^ t) x) (π n)
    have htri4 : ipmDist ℱ ((P_inf ^ t) x) (π n) ≤
        ipmDist ℱ ((P_inf ^ t) x) π_inf + ipmDist ℱ π_inf (π n) :=
      ipmDist_triangle hℱ_bdd ((P_inf ^ t) x) π_inf (π n)
    have ht_le : ipmDist ℱ ((P n ^ t) x) ((P_inf ^ t) x) ≤
        (Finset.range (t + 1)).sup' hne
          (fun i ↦ ipmDist ℱ ((P n ^ i) x) ((P_inf ^ i) x)) :=
      hmax_le t le_rfl
    have h0a : 0 ≤ (Finset.range (t + 1)).sup' hne
        (fun i ↦ ipmDist ℱ ((P n ^ i) x) ((P_inf ^ i) x)) :=
      (ipmDist_nonneg _ _ _).trans (hmax_le 0 (Nat.zero_le t))
    rw [ipmDist_comm ℱ π_inf ((P_inf ^ m) x)] at htri2
    rw [ipmDist_comm ℱ π_inf (π n)] at htri4
    linarith

/-- Uniform-in-time IPM strong interchange for Markov chains: if `ℱ` is a universally bounded
family of measurable functions, each `P n` and `P_inf` has an invariant probability distribution
`π n` / `π_inf` and preserves `ℱ` (`HasFunctionInclusion`), one-step transitions converge
pointwise in `ipmDist ℱ`, `(P_inf ^ m) y` converges in `ipmDist ℱ` to `π_inf` as `m → ∞`, and
`π n` converges in `ipmDist ℱ` to `π_inf` as `n → ∞`, then
`⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) → 0` as `n → ∞` for every `x : S`. -/
theorem tendsto_iSup_ipmDist_pow_of_interchange {ℱ : Set (S → ℝ)}
    (hℱ_meas : ∀ f ∈ ℱ, Measurable f) (hℱ_bdd : IsUniversallyBounded ℱ)
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (hinc : ∀ n, HasFunctionInclusion (P n) ℱ) (hinc_inf : HasFunctionInclusion P_inf ℱ)
    (h1 : ∀ y : S, Tendsto (fun n ↦ ipmDist ℱ (P n y) (P_inf y)) atTop (𝓝 0))
    (h2 : ∀ y : S, Tendsto (fun m ↦ ipmDist ℱ ((P_inf ^ m) y) π_inf) atTop (𝓝 0))
    (h3 : Tendsto (fun n ↦ ipmDist ℱ (π n) π_inf) atTop (𝓝 0)) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨t, ht⟩ := (Metric.tendsto_atTop.mp (h2 x)) (ε / 4) (by linarith)
  have hne : (Finset.range (t + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero t)
  have ht_bound : ipmDist ℱ ((P_inf ^ t) x) π_inf < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ipmDist_nonneg _ _ _)] using ht t le_rfl
  have hchoose : ∀ j ∈ Finset.range (t + 1),
      ∃ N, ∀ n ≥ N, ipmDist ℱ ((P n ^ j) x) ((P_inf ^ j) x) < ε / 8 := fun j _ ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_ipmDist_pow_of_one_step hℱ_meas hℱ_bdd P P_inf hinc h1 j x)) (ε / 8) (by linarith)
    exact ⟨N, fun n hn ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ipmDist_nonneg _ _ _)] using hN n hn⟩
  choose N hN using hchoose
  let N₁ : ℕ := (Finset.range (t + 1)).sup fun j ↦
    if hj : j ∈ Finset.range (t + 1) then N j hj else 0
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp h3) (ε / 8) (by linarith)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have h1_lt : (Finset.range (t + 1)).sup' hne
      (fun j ↦ ipmDist ℱ ((P n ^ j) x) ((P_inf ^ j) x)) < ε / 8 := by
    rw [Finset.sup'_lt_iff]
    intro j hj
    have hNj : N j hj ≤ N₁ := by
      have hle := Finset.le_sup
        (f := fun i ↦ if hi : i ∈ Finset.range (t + 1) then N i hi else 0) hj
      simpa only [hj, ↓reduceDIte] using hle
    exact hN j hj n (hNj.trans ((le_max_left N₁ N₂).trans hn))
  have h2_lt : ipmDist ℱ (π n) π_inf < ε / 8 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (ipmDist_nonneg _ _ _)] using
      hN₂ n ((le_max_right N₁ N₂).trans hn)
  have hiSup_le : ⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) ≤
      2 * ((Finset.range (t + 1)).sup' hne
        (fun j ↦ ipmDist ℱ ((P n ^ j) x) ((P_inf ^ j) x))) +
      2 * ipmDist ℱ (π n) π_inf +
      2 * ipmDist ℱ ((P_inf ^ t) x) π_inf :=
    ciSup_le fun m ↦ ipmDist_pow_le_finset_sup_add hℱ_meas hℱ_bdd P P_inf hπ hπ_inf
      hinc hinc_inf x t hne n m
  have hiSup_nn : 0 ≤ ⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x) := by
    refine le_ciSup_of_le ⟨2 * supBound ℱ, ?_⟩ 0 (ipmDist_nonneg _ _ _)
    rintro _ ⟨m, rfl⟩
    exact ipmDist_le_two_mul_supBound hℱ_bdd _ _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hiSup_nn]
  linarith

/-- Diagonal convergence in `ipmDist ℱ`: if `(P n ^ m) x` approximates `(P_inf ^ m) x` uniformly
in `m` and `(P_inf ^ m) x` converges to `π_inf` in `ipmDist ℱ`, then along any sequence
`m_seq : ℕ → ℕ` tending to `∞`, `ipmDist ℱ ((P n ^ (m_seq n)) x) π_inf → 0`. -/
theorem tendsto_ipmDist_pow_seq_of_interchange {ℱ : Set (S → ℝ)}
    (hℱ_bdd : IsUniversallyBounded ℱ)
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π_inf : Measure S} [IsProbabilityMeasure π_inf]
    (hunif : ∀ x : S, Tendsto (fun n ↦ ⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x))
      atTop (𝓝 0))
    (h2 : ∀ x : S, Tendsto (fun m ↦ ipmDist ℱ ((P_inf ^ m) x) π_inf) atTop (𝓝 0))
    {m_seq : ℕ → ℕ} (hm : Tendsto m_seq atTop atTop) (x : S) :
    Tendsto (fun n ↦ ipmDist ℱ ((P n ^ (m_seq n)) x) π_inf) atTop (𝓝 0) := by
  have hb : ∀ n, BddAbove (range (fun m : ℕ ↦ ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x))) :=
    fun n ↦ ⟨2 * supBound ℱ, by
      rintro _ ⟨m, rfl⟩
      exact ipmDist_le_two_mul_supBound hℱ_bdd ((P n ^ m) x) ((P_inf ^ m) x)⟩
  have hbound : ∀ n, ipmDist ℱ ((P n ^ (m_seq n)) x) π_inf ≤
      (⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x)) +
        ipmDist ℱ ((P_inf ^ (m_seq n)) x) π_inf := fun n ↦
    (ipmDist_triangle hℱ_bdd ((P n ^ (m_seq n)) x) ((P_inf ^ (m_seq n)) x) π_inf).trans
      (add_le_add (le_ciSup (hb n) (m_seq n)) le_rfl)
  have hsum : Tendsto (fun n ↦
      (⨆ m : ℕ, ipmDist ℱ ((P n ^ m) x) ((P_inf ^ m) x)) +
        ipmDist ℱ ((P_inf ^ (m_seq n)) x) π_inf) atTop (𝓝 (0 + 0)) :=
    (hunif x).add ((h2 x).comp hm)
  rw [add_zero] at hsum
  exact squeeze_zero (fun n ↦ ipmDist_nonneg _ _ _) hbound hsum

/-- Uniform-in-time total-variation strong interchange: if each `P n` and `P_inf` has an invariant
probability distribution `π n` / `π_inf`, one-step kernels `P n y` converge in total variation to
`P_inf y`, `(P_inf ^ m) y` converges in total variation to `π_inf` as `m → ∞`, and `π n` converges
in total variation to `π_inf` as `n → ∞`, then
`⨆ m : ℕ, tvDist ((P n ^ m) x) ((P_inf ^ m) x) → 0` as `n → ∞` for every `x : S`. -/
theorem tendsto_iSup_tvDist_pow_of_interchange
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π : ℕ → Measure S} [∀ n, IsProbabilityMeasure (π n)] (hπ : ∀ n, (P n).Invariant (π n))
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (hπ_inf : P_inf.Invariant π_inf)
    (h1 : ∀ y : S, TendstoInTV (fun n ↦ P n y) (P_inf y))
    (h2 : ∀ y : S, TendstoInTV (fun m ↦ (P_inf ^ m) y) π_inf)
    (h3 : TendstoInTV π π_inf) (x : S) :
    Tendsto (fun n ↦ ⨆ m : ℕ, tvDist ((P n ^ m) x) ((P_inf ^ m) x)) atTop (𝓝 0) := by
  have h := tendsto_iSup_ipmDist_pow_of_interchange
    (fun _ ↦ measurable_of_mem_unitBoundedSet) isUniversallyBounded_unitBoundedSet
    P P_inf hπ hπ_inf (fun n ↦ hasFunctionInclusion_unitBoundedSet (P n))
    (hasFunctionInclusion_unitBoundedSet P_inf)
    (fun y ↦ (tendstoInTV_iff_ipmDist_unitBoundedSet _ _).mp (h1 y))
    (fun y ↦ (tendstoInTV_iff_ipmDist_unitBoundedSet _ _).mp (h2 y))
    ((tendstoInTV_iff_ipmDist_unitBoundedSet _ _).mp h3) x
  simpa only [ipmDist_unitBoundedSet_eq_tvDist] using h

end StrongInterchange

/-! ### 4. Uniform Lag-`m` Covariance Convergence -/

section LagCovariance

variable {S : Type*} [MeasurableSpace S]

/-- The lag-`m` covariance `cov[f(X_j), f(X_{j+m})]` of an observable `f : S → ℝ` under the
Markov chain started at `x : S` with transition kernel `Q`. -/
def chainLagCov (Q : Kernel S S) [IsMarkovKernel Q] (f : S → ℝ) (x : S) (j m : ℕ) : ℝ :=
  cov[fun ω : ℕ → S ↦ f (ω j), fun ω : ℕ → S ↦ f (ω (j + m));
    markovChainLaw (Measure.dirac x) Q]

theorem chainLagCov_def (Q : Kernel S S) [IsMarkovKernel Q] (f : S → ℝ) (x : S) (j : ℕ) :
    chainLagCov Q f x j = fun m ↦
      cov[fun ω : ℕ → S ↦ f (ω j), fun ω : ℕ → S ↦ f (ω (j + m));
        markovChainLaw (Measure.dirac x) Q] := by rfl

@[simp, grind =]
theorem chainLagCov_apply (Q : Kernel S S) [IsMarkovKernel Q] (f : S → ℝ) (x : S) (j m : ℕ) :
    chainLagCov Q f x j m =
      cov[fun ω : ℕ → S ↦ f (ω j), fun ω : ℕ → S ↦ f (ω (j + m));
        markovChainLaw (Measure.dirac x) Q] := by rfl

private lemma integral_eval_markovChainLaw_dirac (Q : Kernel S S) [IsMarkovKernel Q]
    (x : S) (k : ℕ) {g : S → ℝ} (hg : Measurable g) :
    ∫ ω, g (ω k) ∂(markovChainLaw (Measure.dirac x) Q) = ∫ z, g z ∂((Q ^ k) x) := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable hg.aestronglyMeasurable,
    markovChainLaw_dirac_map_eval Q x k]

private lemma integral_mul_eval_markovChainLaw_dirac (Q : Kernel S S) [IsMarkovKernel Q]
    (x : S) (j m : ℕ) {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) :
    ∫ ω, f (ω j) * f (ω (j + m)) ∂(markovChainLaw (Measure.dirac x) Q) =
      ∫ z, f z * ∫ y, f y ∂((Q ^ m) z) ∂((Q ^ j) x) := by
  set P := markovChainLaw (Measure.dirac x) Q
  let g_fut : (ℕ → S) → ℝ := fun ω ↦ f (ω m)
  let h_past : (ℕ → S) → ℝ := fun ω ↦ f (ω j)
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hf_bdd x)
  have hg_fut_meas : Measurable g_fut := hf_meas.comp (measurable_pi_apply m)
  have hg_fut_int_shift :
      Integrable g_fut (markovChainLaw (((Q ^ j : Kernel S S) ∘ₘ Measure.dirac x)) Q) :=
    Integrable.of_bound hg_fut_meas.aestronglyMeasurable M
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hf_bdd (ω m))
  have hh_past_meas : StronglyMeasurable[Filtration.piLE j] h_past :=
    (hf_meas.comp (Filtration.adapted_piLE j)).stronglyMeasurable
  have hg_fut_int_P : Integrable (fun ω ↦ g_fut ((shift S)^[j] ω)) P := by
    have hshift :
        P.map (shift S)^[j] = markovChainLaw ((Q ^ j : Kernel S S) ∘ₘ Measure.dirac x) Q :=
      Measure.markovChainLaw_map_shift_iterate (Measure.dirac x) Q j
    have hg_map : Integrable g_fut (P.map (shift S)^[j]) := hshift.symm ▸ hg_fut_int_shift
    exact (integrable_map_measure hg_map.aestronglyMeasurable
      (measurable_shift_iterate j).aemeasurable).mp hg_map
  have hprod_int_P : Integrable (fun ω ↦ h_past ω * g_fut ((shift S)^[j] ω)) P :=
    Integrable.of_bound
      ((hf_meas.comp (measurable_pi_apply j)).mul
        (hg_fut_meas.comp (measurable_shift_iterate j))).aestronglyMeasurable (M * M)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hf_bdd _) (hf_bdd _) (abs_nonneg _) hM0)
  have hcond_pull : P[fun ω ↦ h_past ω * g_fut ((shift S)^[j] ω) | Filtration.piLE j] =ᵐ[P]
      fun ω ↦ h_past ω * P[fun ω' ↦ g_fut ((shift S)^[j] ω') | Filtration.piLE j] ω :=
    condExp_mul_of_stronglyMeasurable_left hh_past_meas hprod_int_P hg_fut_int_P
  have hcond_markov := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac x) Q j
    hg_fut_int_shift
  have hshift_eval : ∀ ω : ℕ → S, g_fut ((shift S)^[j] ω) = f (ω (j + m)) := fun ω ↦ by
    simp [g_fut, shift_iterate_apply, Nat.add_comm]
  have hmarkov_rhs : ∀ z : S, ∫ y, g_fut y ∂(markovChainLaw (Measure.dirac z) Q) =
      ∫ y, f y ∂((Q ^ m) z) := fun z ↦ by
    simpa only [g_fut] using integral_eval_markovChainLaw_dirac Q z m hf_meas
  have h_ae :
      (fun ω ↦ h_past ω * P[fun ω' ↦ g_fut ((shift S)^[j] ω') | Filtration.piLE j] ω) =ᵐ[P]
      fun ω ↦ f (ω j) * ∫ y, f y ∂((Q ^ m) (ω j)) := by
    filter_upwards [hcond_markov] with ω hω
    rw [hω, hmarkov_rhs]
  have hint_prod : ∫ ω, f (ω j) * f (ω (j + m)) ∂P =
      ∫ ω, f (ω j) * ∫ y, f y ∂((Q ^ m) (ω j)) ∂P := by
    calc ∫ ω, f (ω j) * f (ω (j + m)) ∂P
        = ∫ ω, h_past ω * g_fut ((shift S)^[j] ω) ∂P := by
          simp_rw [hshift_eval, h_past]
      _ = ∫ ω, P[fun ω' ↦ h_past ω' * g_fut ((shift S)^[j] ω') | Filtration.piLE j] ω ∂P :=
          (integral_condExp (Filtration.le _ j)).symm
      _ = ∫ ω, h_past ω * P[fun ω' ↦ g_fut ((shift S)^[j] ω') | Filtration.piLE j] ω ∂P :=
          integral_congr_ae hcond_pull
      _ = ∫ ω, f (ω j) * ∫ y, f y ∂((Q ^ m) (ω j)) ∂P := integral_congr_ae h_ae
  have hinner_meas : Measurable fun z : S ↦ f z * ∫ y, f y ∂((Q ^ m) z) :=
    hf_meas.mul (hf_meas.stronglyMeasurable.integral_kernel.measurable)
  rw [hint_prod]
  exact integral_eval_markovChainLaw_dirac Q x j hinner_meas

private lemma chainLagCov_eq_integral_sub (Q : Kernel S S) [IsMarkovKernel Q]
    {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ z, |f z| ≤ M) (x : S) (j m : ℕ) :
    chainLagCov Q f x j m =
      ∫ z, f z * ∫ y, f y ∂((Q ^ m) z) ∂((Q ^ j) x) -
        (∫ z, f z ∂((Q ^ j) x)) * (∫ z, f z ∂((Q ^ (j + m)) x)) := by
  rw [chainLagCov]
  let Pμ := markovChainLaw (Measure.dirac x) Q
  have hX : MemLp (fun ω : ℕ → S ↦ f (ω j)) 2 Pμ :=
    MemLp.of_bound (hf_meas.comp (measurable_pi_apply j)).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  have hY : MemLp (fun ω : ℕ → S ↦ f (ω (j + m))) 2 Pμ :=
    MemLp.of_bound (hf_meas.comp (measurable_pi_apply (j + m))).aestronglyMeasurable M
      (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs]; exact hf_bdd _)
  rw [covariance_eq_sub hX hY]
  simp only [Pi.mul_apply]
  rw [integral_mul_eval_markovChainLaw_dirac Q x j m hf_meas hf_bdd,
    integral_eval_markovChainLaw_dirac Q x j hf_meas,
    integral_eval_markovChainLaw_dirac Q x (j + m) hf_meas]

private lemma abs_integral_sub_le_mul_tvDist {μ η : Measure S}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure η]
    {g : S → ℝ} (hg_m : Measurable g) {C : ℝ} (hC : 0 < C) (hg_b : ∀ z, |g z| ≤ C) :
    |∫ z, g z ∂μ - ∫ z, g z ∂η| ≤ C * tvDist μ η := by
  have hunit : |∫ z, (g z / C) ∂μ - ∫ z, (g z / C) ∂η| ≤ tvDist μ η := by
    rw [← ipmDist_unitBoundedSet_eq_tvDist]
    refine abs_integral_sub_le_ipmDist isUniversallyBounded_unitBoundedSet ⟨hg_m.div_const C, ?_⟩
    intro z
    rw [abs_div, abs_of_pos hC]
    exact div_le_one_of_le₀ (hg_b z) hC.le
  have hscale : ∫ z, g z ∂μ - ∫ z, g z ∂η = C * (∫ z, (g z / C) ∂μ - ∫ z, (g z / C) ∂η) := by
    simp only [integral_div]
    field_simp [hC.ne']
  rw [hscale, abs_mul, abs_of_pos hC]
  exact mul_le_mul_of_nonneg_left hunit hC.le

private lemma abs_chainLagCov_sub_le
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hMpos : 0 < M) (hf_bdd : ∀ z, |f z| ≤ M)
    (x : S) (n j m : ℕ) :
    |chainLagCov (P n) f x j m - chainLagCov P_inf f x j m| ≤
      3 * M ^ 2 * (⨆ k : ℕ, tvDist ((P n ^ k) x) ((P_inf ^ k) x)) +
        M ^ 2 * (∫⁻ z, ENNReal.ofReal
          (⨆ k : ℕ, tvDist ((P n ^ k) z) ((P_inf ^ k) z)) ∂((P_inf ^ j) x)).toReal := by
  let D : S → ℝ := fun z ↦ ⨆ k : ℕ, tvDist ((P n ^ k) z) ((P_inf ^ k) z)
  have hM : 0 ≤ M := hMpos.le
  have hD_bdd_range : ∀ z, BddAbove (range (fun k : ℕ ↦ tvDist ((P n ^ k) z) ((P_inf ^ k) z))) :=
    fun z ↦ ⟨2, by rintro _ ⟨k, rfl⟩; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩
  have hD_bdd : ∀ z, D z ≤ 2 := fun z ↦
    ciSup_le fun k ↦ tvDist_le_two_of_isProbabilityMeasure ((P n ^ k) z) ((P_inf ^ k) z)
  have hD_nn : ∀ z, 0 ≤ D z := fun z ↦ le_ciSup_of_le (hD_bdd_range z) 0 tvDist_nonneg
  have hD_tv_le : ∀ z k, tvDist ((P n ^ k) z) ((P_inf ^ k) z) ≤ D z := fun z k ↦
    le_ciSup (hD_bdd_range z) k
  have hmean_bdd : ∀ (Q : Kernel S S) [IsMarkovKernel Q] (k : ℕ) (z : S),
      |∫ y, f y ∂((Q ^ k) z)| ≤ M := fun Q _ k z ↦ by
    have hnorm : ∀ y, ‖f y‖ ≤ M := fun y ↦ by rw [Real.norm_eq_abs]; exact hf_bdd y
    have hint := norm_integral_le_of_norm_le_const (ae_of_all ((Q ^ k) z) hnorm)
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
      mul_one] using hint
  rw [chainLagCov_eq_integral_sub (P n) hf_meas hf_bdd x j m,
    chainLagCov_eq_integral_sub P_inf hf_meas hf_bdd x j m]
  let g_n : S → ℝ := fun z ↦ f z * ∫ y, f y ∂((P n ^ m) z)
  let g_inf : S → ℝ := fun z ↦ f z * ∫ y, f y ∂((P_inf ^ m) z)
  have hg_n_meas : Measurable g_n :=
    hf_meas.mul hf_meas.stronglyMeasurable.integral_kernel.measurable
  have hg_inf_meas : Measurable g_inf :=
    hf_meas.mul hf_meas.stronglyMeasurable.integral_kernel.measurable
  have hg_n_bdd : ∀ z, |g_n z| ≤ M ^ 2 := fun z ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (hf_bdd z) (hmean_bdd (P n) m z) (abs_nonneg _) hM
  have hg_inf_bdd : ∀ z, |g_inf z| ≤ M ^ 2 := fun z ↦ by
    rw [abs_mul, sq]
    exact mul_le_mul (hf_bdd z) (hmean_bdd P_inf m z) (abs_nonneg _) hM
  have hg_n_int_inf : Integrable g_n ((P_inf ^ j) x) :=
    Integrable.of_bound hg_n_meas.aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hg_n_bdd z)
  have hg_inf_int_inf : Integrable g_inf ((P_inf ^ j) x) :=
    Integrable.of_bound hg_inf_meas.aestronglyMeasurable (M ^ 2)
      (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hg_inf_bdd z)
  have hterm1_split : ∫ z, g_n z ∂((P n ^ j) x) - ∫ z, g_inf z ∂((P_inf ^ j) x) =
      (∫ z, g_n z ∂((P n ^ j) x) - ∫ z, g_n z ∂((P_inf ^ j) x)) +
        ∫ z, (g_n z - g_inf z) ∂((P_inf ^ j) x) := by
    rw [integral_sub hg_n_int_inf hg_inf_int_inf]; ring
  have h1a : |∫ z, g_n z ∂((P n ^ j) x) - ∫ z, g_n z ∂((P_inf ^ j) x)| ≤ M ^ 2 * D x :=
    (abs_integral_sub_le_mul_tvDist hg_n_meas (sq_pos_of_pos hMpos) hg_n_bdd).trans
      (mul_le_mul_of_nonneg_left (hD_tv_le x j) (sq_nonneg M))
  have h1b_top : ∫⁻ z, ENNReal.ofReal (D z) ∂((P_inf ^ j) x) ≠ ∞ := by
    have hle : ∫⁻ z, ENNReal.ofReal (D z) ∂((P_inf ^ j) x) ≤
        ∫⁻ _ : S, ENNReal.ofReal 2 ∂((P_inf ^ j) x) :=
      lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hD_bdd z)
    refine (hle.trans_lt ?_).ne
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  have h1b : |∫ z, (g_n z - g_inf z) ∂((P_inf ^ j) x)| ≤
      M ^ 2 * (∫⁻ z, ENNReal.ofReal (D z) ∂((P_inf ^ j) x)).toReal := by
    have hnorm : |∫ z, (g_n z - g_inf z) ∂((P_inf ^ j) x)| ≤
        (∫⁻ z, ENNReal.ofReal ‖g_n z - g_inf z‖ ∂((P_inf ^ j) x)).toReal := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_lintegral_norm (fun z ↦ g_n z - g_inf z)
    have hpt : ∀ z, ENNReal.ofReal ‖g_n z - g_inf z‖ ≤ ENNReal.ofReal (M ^ 2 * D z) := fun z ↦ by
      rw [Real.norm_eq_abs]
      apply ENNReal.ofReal_le_ofReal
      have hfact : g_n z - g_inf z =
          f z * (∫ y, f y ∂((P n ^ m) z) - ∫ y, f y ∂((P_inf ^ m) z)) := by
        simp only [g_n, g_inf]; ring
      rw [hfact, abs_mul]
      calc |f z| * |∫ y, f y ∂((P n ^ m) z) - ∫ y, f y ∂((P_inf ^ m) z)|
          ≤ M * (M * tvDist ((P n ^ m) z) ((P_inf ^ m) z)) :=
            mul_le_mul (hf_bdd z)
              (abs_integral_sub_le_mul_tvDist hf_meas hMpos hf_bdd) (abs_nonneg _) hM
        _ ≤ M * (M * D z) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hD_tv_le z m) hM) hM
        _ = M ^ 2 * D z := by ring
    have hl_mono : ∫⁻ z, ENNReal.ofReal ‖g_n z - g_inf z‖ ∂((P_inf ^ j) x) ≤
        ∫⁻ z, ENNReal.ofReal (M ^ 2 * D z) ∂((P_inf ^ j) x) := lintegral_mono hpt
    have hpull : ∫⁻ z, ENNReal.ofReal (M ^ 2 * D z) ∂((P_inf ^ j) x) =
        ENNReal.ofReal (M ^ 2) * ∫⁻ z, ENNReal.ofReal (D z) ∂((P_inf ^ j) x) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg M)]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have htoReal := ENNReal.toReal_mono (by
      rw [hpull]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1b_top) hl_mono
    rw [hpull, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg M)] at htoReal
    exact hnorm.trans htoReal
  have hterm2 : |(∫ z, f z ∂((P n ^ j) x)) * (∫ z, f z ∂((P n ^ (j + m)) x)) -
      (∫ z, f z ∂((P_inf ^ j) x)) * (∫ z, f z ∂((P_inf ^ (j + m)) x))| ≤
      2 * M ^ 2 * D x := by
    have hprod_split :
        (∫ z, f z ∂((P n ^ j) x)) * (∫ z, f z ∂((P n ^ (j + m)) x)) -
          (∫ z, f z ∂((P_inf ^ j) x)) * (∫ z, f z ∂((P_inf ^ (j + m)) x)) =
          (∫ z, f z ∂((P n ^ j) x) - ∫ z, f z ∂((P_inf ^ j) x)) *
            (∫ z, f z ∂((P n ^ (j + m)) x)) +
          (∫ z, f z ∂((P_inf ^ j) x)) *
            (∫ z, f z ∂((P n ^ (j + m)) x) - ∫ z, f z ∂((P_inf ^ (j + m)) x)) := by ring
    rw [hprod_split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h2a : |∫ z, f z ∂((P n ^ j) x) - ∫ z, f z ∂((P_inf ^ j) x)| *
        |∫ z, f z ∂((P n ^ (j + m)) x)| ≤ (M * D x) * M :=
      mul_le_mul ((abs_integral_sub_le_mul_tvDist hf_meas hMpos hf_bdd).trans
        (mul_le_mul_of_nonneg_left (hD_tv_le x j) hM))
        (hmean_bdd (P n) (j + m) x) (abs_nonneg _) (mul_nonneg hM (hD_nn x))
    have h2b : |∫ z, f z ∂((P_inf ^ j) x)| *
        |∫ z, f z ∂((P n ^ (j + m)) x) - ∫ z, f z ∂((P_inf ^ (j + m)) x)| ≤
        M * (M * D x) :=
      mul_le_mul (hmean_bdd P_inf j x)
        ((abs_integral_sub_le_mul_tvDist hf_meas hMpos hf_bdd).trans
          (mul_le_mul_of_nonneg_left (hD_tv_le x (j + m)) hM))
        (abs_nonneg _) hM
    linarith [show (M * D x) * M + M * (M * D x) = 2 * M ^ 2 * D x by ring]
  have hdiff_eq :
      (∫ z, g_n z ∂((P n ^ j) x) -
        (∫ z, f z ∂((P n ^ j) x)) * (∫ z, f z ∂((P n ^ (j + m)) x))) -
      (∫ z, g_inf z ∂((P_inf ^ j) x) -
        (∫ z, f z ∂((P_inf ^ j) x)) * (∫ z, f z ∂((P_inf ^ (j + m)) x))) =
      (∫ z, g_n z ∂((P n ^ j) x) - ∫ z, g_inf z ∂((P_inf ^ j) x)) -
        ((∫ z, f z ∂((P n ^ j) x)) * (∫ z, f z ∂((P n ^ (j + m)) x)) -
          (∫ z, f z ∂((P_inf ^ j) x)) * (∫ z, f z ∂((P_inf ^ (j + m)) x))) := by ring
  rw [hdiff_eq]
  refine (abs_sub _ _).trans ?_
  rw [hterm1_split]
  linarith [abs_add_le (∫ z, g_n z ∂((P n ^ j) x) - ∫ z, g_n z ∂((P_inf ^ j) x))
    (∫ z, (g_n z - g_inf z) ∂((P_inf ^ j) x))]

/-- Uniform-in-`(j, m)` lag covariance approximation under total-variation strong interchange: if
`(P n ^ m) z` converges uniformly in `m` to `(P_inf ^ m) z` in total variation for every state `z`,
and `(P_inf ^ j) x` converges in total variation to an equilibrium probability measure `π_inf` as
`j → ∞`, then all lag-`m` covariances `chainLagCov (P n) f x j m` converge uniformly in `(j, m)`
to `chainLagCov P_inf f x j m` for every bounded measurable observable `f`. -/
theorem tendsto_iSup_abs_cov_sub_of_interchange
    (P : ℕ → Kernel S S) [∀ n, IsMarkovKernel (P n)] (P_inf : Kernel S S) [IsMarkovKernel P_inf]
    {π_inf : Measure S} [IsProbabilityMeasure π_inf] (x : S)
    (hunif : ∀ z : S, Tendsto (fun n ↦ ⨆ m : ℕ, tvDist ((P n ^ m) z) ((P_inf ^ m) z))
      atTop (𝓝 0))
    (h2 : TendstoInTV (fun j ↦ (P_inf ^ j) x) π_inf)
    {f : S → ℝ} (hf_meas : Measurable f) {M : ℝ} (hM : 0 ≤ M) (hf_bdd : ∀ z, |f z| ≤ M) :
    Tendsto (fun n ↦ ⨆ p : ℕ × ℕ, |chainLagCov (P n) f x p.1 p.2 -
        chainLagCov P_inf f x p.1 p.2|) atTop (𝓝 0) := by
  by_cases hM0 : M = 0
  · subst hM0
    have hf0 : f = 0 := funext fun z ↦ abs_eq_zero.mp (le_antisymm (hf_bdd z) (abs_nonneg _))
    simp [hf0, chainLagCov]
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let D : ℕ → S → ℝ := fun n z ↦ ⨆ m : ℕ, tvDist ((P n ^ m) z) ((P_inf ^ m) z)
  have hD_bdd : ∀ n z, D n z ≤ 2 := fun n z ↦
    ciSup_le fun m ↦ tvDist_le_two_of_isProbabilityMeasure ((P n ^ m) z) ((P_inf ^ m) z)
  have hD_nn : ∀ n z, 0 ≤ D n z := fun n z ↦
    le_ciSup_of_le ⟨2, by rintro _ ⟨m, rfl⟩; exact tvDist_le_two_of_isProbabilityMeasure _ _⟩
      0 tvDist_nonneg
  have h_lintegral_tv_split :
      ∀ (μ η : Measure S) [IsProbabilityMeasure μ] [IsProbabilityMeasure η] (n : ℕ),
      (∫⁻ z, ENNReal.ofReal (D n z) ∂μ).toReal ≤
        (∫⁻ z, ENNReal.ofReal (D n z) ∂η).toReal + 2 * tvDist μ η := fun μ η _ _ n ↦ by
    obtain ⟨h, hh_meas, hh_le, hh_eq⟩ :=
      exists_measurable_le_lintegral_eq μ (fun z ↦ ENNReal.ofReal (D n z))
    have hh_bdd : ∀ z, |(h z).toReal| ≤ 2 := fun z ↦ by
      rw [abs_of_nonneg ENNReal.toReal_nonneg]
      have hle2 : h z ≤ ENNReal.ofReal 2 :=
        (hh_le z).trans (ENNReal.ofReal_le_ofReal (hD_bdd n z))
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle2
    have hh_int : ∀ (ν : Measure S) [IsProbabilityMeasure ν],
        (∫⁻ z, h z ∂ν).toReal = ∫ z, (h z).toReal ∂ν := fun ν _ ↦
      (integral_toReal hh_meas.aemeasurable <| ae_of_all ν fun z ↦
        (hh_le z).trans_lt <| lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (hD_bdd n z))
          ENNReal.ofReal_lt_top).symm
    have h_sub : |∫ z, (h z).toReal ∂μ - ∫ z, (h z).toReal ∂η| ≤ 2 * tvDist μ η :=
      abs_integral_sub_le_mul_tvDist hh_meas.ennreal_toReal two_pos hh_bdd
    have h_η_mono : (∫⁻ z, h z ∂η).toReal ≤ (∫⁻ z, ENNReal.ofReal (D n z) ∂η).toReal :=
      ENNReal.toReal_mono (by
        have hle : ∫⁻ z, ENNReal.ofReal (D n z) ∂η ≤ ∫⁻ _ : S, ENNReal.ofReal 2 ∂η :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hD_bdd n z)
        refine (hle.trans_lt ?_).ne
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
        (lintegral_mono hh_le)
    rw [hh_eq, hh_int μ]
    linarith [(abs_le.mp h_sub).2, hh_int η]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp (tendstoInTV_iff.mp h2)) (ε / (12 * M ^ 2))
    (div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hMpos)))
  have hJ_bound : ∀ j ≥ J, tvDist ((P_inf ^ j) x) π_inf < ε / (12 * M ^ 2) := fun j hj ↦ by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] using hJ j hj
  have hchoose : ∀ j ∈ Finset.range (J + 1), ∃ N, ∀ n ≥ N,
      (∫⁻ z, ENNReal.ofReal (D n z) ∂((P_inf ^ j) x)).toReal < ε / (3 * M ^ 2) := fun j _ ↦ by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      (tendsto_toReal_lintegral_ofReal_zero hD_bdd hunif ((P_inf ^ j) x)))
      (ε / (3 * M ^ 2)) (div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hMpos)))
    exact ⟨N, fun n hn ↦ by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using hN n hn⟩
  choose N_j hN_j using hchoose
  let N_fin : ℕ := (Finset.range (J + 1)).sup fun j ↦
    if hj : j ∈ Finset.range (J + 1) then N_j j hj else 0
  obtain ⟨N_pi, hN_pi⟩ := (Metric.tendsto_atTop.mp
    (tendsto_toReal_lintegral_ofReal_zero hD_bdd hunif π_inf)) (ε / (6 * M ^ 2))
    (div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hMpos)))
  obtain ⟨N_x, hN_x⟩ := (Metric.tendsto_atTop.mp (hunif x)) (ε / (9 * M ^ 2))
    (div_pos hε (mul_pos (by norm_num) (sq_pos_of_pos hMpos)))
  refine ⟨max N_fin (max N_pi N_x), fun n hn ↦ ?_⟩
  have hDx : D n x < ε / (9 * M ^ 2) := by
    simpa only [D, Real.dist_eq, sub_zero, abs_of_nonneg (hD_nn n x)] using
      hN_x n ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hDpi : (∫⁻ z, ENNReal.ofReal (D n z) ∂π_inf).toReal < ε / (6 * M ^ 2) := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] using
      hN_pi n ((le_max_left _ _).trans ((le_max_right _ _).trans hn))
  have h_unif_j : ∀ j : ℕ, (∫⁻ z, ENNReal.ofReal (D n z) ∂((P_inf ^ j) x)).toReal ≤
      ε / (3 * M ^ 2) := fun j ↦ by
    by_cases hj : j ≤ J
    · have hj_mem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hNj : N_j j hj_mem ≤ N_fin := by
        have hle := Finset.le_sup
          (f := fun i ↦ if hi : i ∈ Finset.range (J + 1) then N_j i hi else 0) hj_mem
        simpa only [hj_mem, ↓reduceDIte] using hle
      exact (hN_j j hj_mem n (hNj.trans ((le_max_left _ _).trans hn))).le
    · have hgt : J ≤ j := le_of_not_ge hj
      have hsplit := h_lintegral_tv_split ((P_inf ^ j) x) π_inf n
      have htvj := (hJ_bound j hgt).le
      have h_eq12 : ε / (6 * M ^ 2) + 2 * (ε / (12 * M ^ 2)) = ε / (3 * M ^ 2) := by
        field_simp [hMpos.ne']; ring
      linarith
  have h_sup_le : ⨆ p : ℕ × ℕ, |chainLagCov (P n) f x p.1 p.2 -
      chainLagCov P_inf f x p.1 p.2| ≤ 3 * M ^ 2 * D n x + M ^ 2 * (ε / (3 * M ^ 2)) := by
    refine ciSup_le fun p ↦ ?_
    exact (abs_chainLagCov_sub_le P P_inf hf_meas hMpos hf_bdd x n p.1 p.2).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h_unif_j p.1) (sq_nonneg M)))
  have h_sup_nn : 0 ≤ ⨆ p : ℕ × ℕ, |chainLagCov (P n) f x p.1 p.2 -
      chainLagCov P_inf f x p.1 p.2| := by
    refine le_ciSup_of_le ⟨3 * M ^ 2 * 2 + M ^ 2 * 2, ?_⟩ (0, 0) (abs_nonneg _)
    rintro _ ⟨⟨j, m⟩, rfl⟩
    have hD_le2 := hD_bdd n x
    have hL_le2 : (∫⁻ z, ENNReal.ofReal (D n z) ∂((P_inf ^ j) x)).toReal ≤ 2 := by
      have hle : ∫⁻ z, ENNReal.ofReal (D n z) ∂((P_inf ^ j) x) ≤
          ∫⁻ _ : S, ENNReal.ofReal 2 ∂((P_inf ^ j) x) :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hD_bdd n z)
      have hto := ENNReal.toReal_mono (by
        rw [lintegral_const]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne) hle
      simpa [lintegral_const] using hto
    exact (abs_chainLagCov_sub_le P P_inf hf_meas hMpos hf_bdd x n j m).trans (add_le_add
      (mul_le_mul_of_nonneg_left hD_le2 (by positivity))
      (mul_le_mul_of_nonneg_left hL_le2 (sq_nonneg M)))
  have h_num1 : 3 * M ^ 2 * D n x < ε / 3 := by
    have h1 := mul_lt_mul_of_pos_left hDx
      (mul_pos (by norm_num : (0 : ℝ) < 3) (sq_pos_of_pos hMpos))
    have h_eq : 3 * M ^ 2 * (ε / (9 * M ^ 2)) = ε / 3 := by
      field_simp [hMpos.ne']
      ring
    linarith
  have h_num2 : M ^ 2 * (ε / (3 * M ^ 2)) = ε / 3 := by
    field_simp [hMpos.ne']
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_sup_nn]
  linarith

end LagCovariance

end Papers.arxiv_2505_03168
